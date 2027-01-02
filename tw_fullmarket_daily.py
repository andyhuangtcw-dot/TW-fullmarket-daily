# -*- coding: utf-8 -*-
"""台股全市場每日自動分析（GitHub Actions 用）

流程：
  1. 判斷今天是不是交易日、FinMind 今天的收盤資料到了沒（看加權指數最新日期）
  2. 上市＋上櫃全部股票分批分析（每批 150 檔存一次進度到 state/）
     FinMind 每小時額度：限速每小時 5,400 次（留 600 次給日報／手動用 App）；萬一撞到上限就暫停、每 60 秒重試
  3. 時間快用完（預設 320 分鐘）就存檔結束，下一次排程接著跑
  4. 全部跑完 → 🔥B方案建議持股、本月建議組合（主力20）、大盤溫度計 → 寄 Email（摘要＋Excel＋進度檔）

本機測試：
  FINMIND_TOKEN=xxx python tw_fullmarket_daily.py --force --no-mail
"""
import argparse
import datetime as dt
import glob
import json
import os
import re
import smtplib
import sys
import threading
import time
from email.message import EmailMessage
from zoneinfo import ZoneInfo

import pandas as pd

import stock_analyzer_poc as U

HERE = os.path.dirname(os.path.abspath(__file__))
STATE = os.path.join(HERE, 'state')
TPE = ZoneInfo('Asia/Taipei')


class TimeBudget(BaseException):
    """時間用完：BaseException 才不會被 full_market_analyze 內的 except Exception 吃掉"""


def log(*a):
    print(dt.datetime.now(TPE).strftime('%H:%M:%S'), *a, flush=True)


# ── FinMind 限速＋額度用完自動等待 ──────────────────────────────────
_orig_api_get = U.api_get
_lock = threading.Lock()
_last = [0.0]
STATS = dict(calls=0, waits=0)


def install_throttle(per_hour, max_wait_min=70):
    gap = 3600.0 / max(per_hour, 1)

    def api_get(params, token, timeout=30):
        waited = 0.0
        while True:
            with _lock:
                w = _last[0] + gap - time.time()
                if w > 0:
                    time.sleep(w)
                _last[0] = time.time()
            STATS['calls'] += 1
            try:
                return _orig_api_get(params, token, timeout)
            except U.FinMindQuotaError:
                if waited >= max_wait_min * 60:
                    raise
                if STATS['waits'] % 10 == 0:
                    log(f'⏳ FinMind 額度用完，等待重試（已等 {waited / 60:.0f} 分）')
                STATS['waits'] += 1
                time.sleep(60)
                waited += 60
    U.api_get = api_get   # 模組內所有 fetch_* 都透過這個名字呼叫


def finmind_user_info(token):
    """FinMind 帳號狀態（等級、每小時上限、這小時已用）"""
    try:
        import requests
        j = requests.get('https://api.web.finmindtrade.com/v2/user_info', params={'token': token}, timeout=30).json()
        keep = {k: j.get(k) for k in ('status', 'msg', 'level', 'level_title', 'api_request_limit', 'api_request_limit_hour', 'user_count') if k in j}
        return '、'.join(f'{k}={v}' for k, v in keep.items()) or str(j)[:200]
    except Exception as e:  # noqa
        return f'查詢失敗：{e}'


def paths(d):
    # 檔名加市場前綴：台股、美股放在同一個 repo 也不會互相覆蓋
    return (os.path.join(STATE, f'tw_progress_{d}.json.gz'), os.path.join(STATE, f'tw_done_{d}.json.gz'),
            os.path.join(STATE, f'tw_mailed_{d}.txt'))


def cleanup(keep_days=10):
    cut = dt.date.today() - dt.timedelta(days=keep_days)
    for f in glob.glob(os.path.join(STATE, '*_20*')):
        try:
            m = re.search(r'(20\d\d-\d\d-\d\d)', os.path.basename(f))
            if m and dt.date.fromisoformat(m.group(1)) < cut:
                os.remove(f)
            continue
            if dt.date.fromisoformat(os.path.basename(f).split('_')[1][:10]) < cut:
                os.remove(f)
        except Exception:  # noqa
            pass


PREV_TD = {}   # 2026-12-19 {分析日: 前一個交易日}（從加權指數日線取，處理平日休市，例如春節、颱風假）


import calendar as _cal


def _due(d, prev, days):
    """d 是不是 days（每月幾日，遇假日順延）的檢查日；日期超過當月天數就用月底"""
    for k in days:
        for base in {d.replace(day=1), prev.replace(day=1)}:
            t = base.replace(day=min(k, _cal.monthrange(base.year, base.month)[1]))
            if prev < t <= d:
                return True
    return False


# 2027-01 起 B方案分 3 份（每份 1/3 資金、各自 5 檔、各自檢查日），合計再加波動目標（近20日年化波動 >25% 按比例減碼，變動 <10% 不調）
BPLAN_TR = {'A': (5, 20), 'B': (2, 17), 'C': (14, 29)}   # 2026-12-31 C 份 15/30→14/29（2 月 29 日以後＝月底）；B 份 10/25→2/17：避開每月 8～13 日（營收公布前後檢查最弱）
BPLAN_VT, BPLAN_VT_BAND = 0.25, 0.10


def check_day_info(d, prev=None):
    """B方案檢查日：每月 CHECK_DAYS（2026-12-19 起 5 日、20 日，跟 App 同步）；遇假日順延到之後第一個交易日。
    prev＝前一個交易日（有加權指數日線就用真的交易日，避免檢查日剛好平日休市被跳過；沒有就用前一個平日近似）"""
    if prev is None:
        prev = d - dt.timedelta(days=1)
        while prev.weekday() >= 5:
            prev -= dt.timedelta(days=1)
    for k in U.CHECK_DAYS:
        for base in {d.replace(day=1), prev.replace(day=1)}:   # 前一交易日可能在上個月（例如月初連假）
            t = base.replace(day=k)
            if prev < t <= d:
                return True, f'今天是檢查日（{k} 日{"，假日順延" if t != d else ""}）：留命中≥8 前5檔、命中數仍≥{U.HOT_KEEP} 的持股，其他賣掉（仍標 🚀進攻 的續抱）'
    nxt = sorted(d.replace(day=k) for k in U.CHECK_DAYS if d.replace(day=k) > d)
    if not nxt:
        nxt = [(d.replace(day=28) + dt.timedelta(days=4)).replace(day=U.CHECK_DAYS[0])]
    return False, f'非檢查日（下次 {nxt[0]:%m/%d}）：只補空位、不賣（停損照常：跌超過 {U.HOT_STOP}% 且沒標 🚀 就賣）'


def analyze(token, d, max_min, chunk, K):
    prog, done_f, _ = paths(d)
    stocks = [str(x) for x in K['TWSE_LIST'] + K['TPEX_LIST']]
    resume = None
    if os.path.exists(prog):
        with open(prog, 'rb') as fh:
            resume = U.fm_ckpt_load(fh)
        log(f"♻️ 接續：已分析 {len(resume.get('done') or [])}/{len(stocks)} 檔")
    log(f'上市＋上櫃 {len(stocks)} 檔，開始分析')
    t0 = time.time()

    def on_batch(state, k, nb):
        with open(prog, 'wb') as fh:
            fh.write(U.fm_ckpt_bytes(state))
        el = (time.time() - t0) / 60
        log(f'第 {k}/{nb} 批完成，已分析 {len(state["done"])} 檔，候選 {len(state["cand_ids"])}，API {STATS["calls"]} 次，耗時 {el:.0f} 分')
        if el > max_min and k < nb:
            raise TimeBudget()

    ex_flags = dict(rev=True, pxyoy=True, inst=True, pe=True)   # 與 App 全市場分批相同
    cands, pool = U.full_market_analyze(stocks, token, 180, False, ex_flags, U.VP_DEFAULTS, 0.0, K, chunk,
                                        log=lambda m: None, resume=resume, on_batch=on_batch)
    lc = [dict(stockId=r['stockId'], name=r.get('name'), total=r.get('total'), row=r.get('row') or {}, lite=True) for r in cands]
    final = dict(v=1, date=d, stocks=stocks, done=stocks, cand_ids=[str(r['stockId']) for r in cands], pool=pool + lc, diag={})
    with open(done_f, 'wb') as fh:
        fh.write(U.fm_ckpt_bytes(final))
    if os.path.exists(prog):
        os.remove(prog)
    log(f'✅ 全市場完成：{len(pool) + len(cands)} 檔，候選 {len(cands)} 檔，API {STATS["calls"]} 次')
    return cands, pool


def safe(fn, default=None, tag=''):
    try:
        return fn()
    except Exception as ex:  # noqa
        log(f'⚠️ {tag} 失敗：{ex}')
        ERRS.append(f'{tag}：{str(ex)[:120]}')
        return default


ERRS = []
SHOW = ['精選', 'S+W命中數', '全天候', '🎯高勝率', '⚠️高回撤', '類股', '股票', '名稱', '股價', '月線位置', '量比', '🫧量縮未多排', '多方力道', '組合型態', '型態確認', '今日K棒', '均線排列', '⚠️K線警示', '🐇等待', '📈飆股型態', '趨勢（朱）', '⚡短線', '🎯大漲機率']   # 2026-12-13 加型態確認；12-14 加⚡短線、📈飆股型態


def _roc_date(x):
    """'115/12/18'、'1151218' → date"""
    t = re.sub(r'[^0-9]', '', str(x))
    if len(t) != 7:
        return None
    try:
        return dt.date(int(t[:3]) + 1911, int(t[3:5]), int(t[5:7]))
    except ValueError:
        return None


def fetch_alerts(d):
    """2026-12-20 注意股／處置股：證交所 OpenAPI＋櫃買中心公告（GitHub 上 www.twse.com.tw 連不到，上市只能用 openapi）
    回傳 {代號: dict(lv='處置'|'可能處置'|'注意', n=第幾次, txt=標籤)}，只標「下一個交易日還在處置期間（或剛公布、明天開始）」的處置股"""
    import requests
    D = dt.date.fromisoformat(d)
    nxt = D + dt.timedelta(days=1)
    H = {'User-Agent': 'Mozilla/5.0'}
    rank = {'注意': 1, '可能處置': 2, '處置': 3}
    out, err = {}, []

    def put(code, lv, n, txt):
        code = str(code).strip()
        if code and (code not in out or rank[lv] > rank[out[code]['lv']]):
            out[code] = dict(lv=lv, n=n, txt=txt)

    def disp(code, period, meas):
        ps = re.split(r'[~～]', str(period))
        a, b = _roc_date(ps[0]), _roc_date(ps[-1])
        if b and b >= nxt:
            n = 2 if ('第二' in str(meas) or '再次' in str(meas)) else 1
            put(code, '處置', n, f"⛔處置{'（第二次，所有委託要預收款券）' if n == 2 else '（第一次）'} {a:%m/%d}～{b:%m/%d}" if a else '⛔處置')

    def tpex(kind, a, b):
        u = f'https://www.tpex.org.tw/www/zh-tw/bulletin/{kind}?startDate={a:%Y/%m/%d}&endDate={b:%Y/%m/%d}&response=json'
        t = requests.get(u, timeout=30, headers=H).json()['tables'][0]
        f = {k: i for i, k in enumerate(t['fields'])}
        return f, t['data']
    try:   # 上市處置
        for x in requests.get('https://openapi.twse.com.tw/v1/announcement/punish', timeout=30, headers=H).json():
            disp(x.get('Code'), x.get('DispositionPeriod', ''), x.get('DispositionMeasures', ''))
    except Exception as e:  # noqa: BLE001
        err.append(f'上市處置：{e}')
    try:   # 上櫃處置
        f, rows = tpex('disposal', D - dt.timedelta(days=20), D + dt.timedelta(days=5))
        for r in rows:
            disp(r[f['證券代號']], r[f['處置起訖時間']], r[f.get('處置措施', 0)])
    except Exception as e:  # noqa: BLE001
        err.append(f'上櫃處置：{e}')
    try:   # 上市注意（OpenAPI 只有最新一個交易日）
        for x in requests.get('https://openapi.twse.com.tw/v1/announcement/notice', timeout=30, headers=H).json():
            if x.get('Code') and _roc_date(x.get('Date')) == D:
                put(x['Code'], '注意', 1, '⚠️注意股')
    except Exception as e:  # noqa: BLE001
        err.append(f'上市注意：{e}')
    try:   # 上櫃注意
        f, rows = tpex('attention', D, D)
        for r in rows:
            put(r[f['證券代號']], '注意', 1, '⚠️注意股')
    except Exception as e:  # noqa: BLE001
        err.append(f'上櫃注意：{e}')
    try:   # 上櫃：注意累計次數可能達處置標準
        f, rows = tpex('warning', D, D)
        for r in rows:
            put(r[f['證券代號']], '可能處置', 0, '🔶可能被處置（' + str(r[-1])[:40] + '）')
    except Exception as e:  # noqa: BLE001
        err.append(f'上櫃可能處置：{e}')
    for e in err:
        log('⚠️ 注意／處置股抓取失敗', e)
    return out, err


def write_bplan(d, df, ha, R):
    """2026-12-16 B方案下單訊號檔 state/bplan_<日期>.json：給本機的永豐 Shioaji 下單工具讀（只有股票代號、名稱、價格，不含任何個人資料）"""
    hot = [str(x) for x in ha['股票']] if ha is not None and len(ha) else []
    att = [str(x) for x in df.loc[df['組合型態'] == U.COMBO_STYLE_ICON['進攻'], '股票']] if df is not None and '組合型態' in df.columns else []
    px = {}
    if df is not None and len(df) and '股價' in df.columns:
        px = {str(a): float(b) for a, b in zip(df['股票'], pd.to_numeric(df['股價'], errors='coerce')) if pd.notna(b)}
    nm = {str(a): str(b) for a, b in zip(df['股票'], df['名稱'])} if df is not None and len(df) else {}
    hits = {}   # 2026-12-19 續抱門檻：所有分析到、命中數 ≥HOT_KEEP 的股票（檢查日命中仍≥6 的持股續抱）
    if df is not None and len(df) and 'S+W命中數' in df.columns:
        hits = {str(a): U._hitn(b) for a, b in zip(df['股票'], df['S+W命中數']) if U._hitn(b) >= U.HOT_KEEP}
    # 2026-12-30 續抱改看「近 5 個交易日平均命中數」≥HOT_KEEP（回測 2010–2017：年化 21.9%→27.2%、回撤 −32.9%→−30.0%，前後兩段都較好）
    hits5 = {}
    try:
        hp_ = os.path.join(STATE, 'hit_hist.json')
        hh = json.load(open(hp_, encoding='utf-8')) if os.path.exists(hp_) else {}
        if df is not None and len(df) and 'S+W命中數' in df.columns:
            hh[d] = {str(a): U._hitn(b) for a, b in zip(df['股票'], df['S+W命中數'])}
        hh = {k: hh[k] for k in sorted(hh) if k <= d}
        hh = {k: hh[k] for k in sorted(hh)[-5:]}
        json.dump(hh, open(hp_, 'w', encoding='utf-8'), ensure_ascii=False, separators=(',', ':'))
        acc = {}
        for day in hh.values():
            for k_, v_ in day.items():
                acc.setdefault(k_, []).append(v_)
        hits5 = {k_: round(sum(v_) / len(v_), 2) for k_, v_ in acc.items() if sum(v_) / len(v_) >= U.HOT_KEEP}
    except Exception as ex:  # noqa
        log('⚠️ 近5日命中數失敗，續抱改用當天命中數：', ex)
        hits5 = dict(hits)
    out = dict(v=3, date=d, hot_keep=U.HOT_KEEP, hits=hits, hits5=hits5, keep_by='hits5', due=bool(R.get('chk')),
               due_tr=R.get('due_tr') or {}, tr_days={k: list(v) for k, v in BPLAN_TR.items()}, vt=BPLAN_VT, vt_band=BPLAN_VT_BAND, nobuy=bool(R.get('nobuy')), r5=R.get('r5'),
               hot_n=U.HOT_N, hot_min=U.HOT_MIN, hot_cap=U.HOT_CAP, hot_stop=U.HOT_STOP,
               hot=hot, att=att, analyzed=[str(x) for x in (df['股票'] if df is not None and len(df) else [])],
               names={k: nm.get(k, '') for k in set(hot) | set(att) | set(hits) | set(hits5)}, price={k: px[k] for k in set(hot) | set(att) | set(hits) | set(hits5) if k in px},
               alerts=R.get('alerts') or {},   # 2026-12-20 注意股／處置股
               short=R.get('short_ids') or [], short_min=U.SHORT_MIN, short_hold=U.SHORT_HOLD, short_n=U.SHORT_N, short_slots=U.SHORT_SLOTS)   # 2026-12-21 ⚡短線
    _ex = set(out['short']) - set(out['names'])
    out['names'].update({k: nm.get(k, '') for k in _ex}); out['price'].update({k: px[k] for k in _ex if k in px})
    with open(os.path.join(STATE, f'bplan_{d}.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False)
    return out


PAPER = os.path.join(STATE, 'bplan_paper.json')
PAPER_FEE = 0.001425 * 0.2   # 2026-12-31 手續費 2 折（0.0285%）
PAPER_COST = (PAPER_FEE, PAPER_FEE + 0.003)   # 買：手續費；賣：手續費＋證交稅 0.3%（滑價另計，未扣）


def paper_update(d, sig, token, path=None, due=None, pxs=None, save=True):
    """2026-12-27 B方案模擬淨值：每天依訊號檔照規則模擬（今天決定 → 下一個交易日收盤成交），存 state/bplan_paper.json。
    跟回測同一套規則：檢查日換股（前 HOT_N 名＋命中≥HOT_KEEP 續抱＋🚀 續抱）、非檢查日只停損與補空位、停損後到下個檢查日前不買回、
    大盤5日急跌不買、等權（單檔上限 HOT_CAP%）。用來在 3～6 個月後跟回測比較，不會下任何單"""
    path = path or PAPER
    st = json.load(open(path, encoding='utf-8')) if os.path.exists(path) else \
        dict(start=d, cash=100.0, pos={}, pend=None, ban=[], hist=[], trades=[])
    if st['hist'] and st['hist'][-1][0] >= d:
        return st
    pxs = pxs if pxs is not None else dict(sig.get('price') or {})

    def close(sid):
        if sid in pxs:
            return pxs[sid]
        try:
            j = U.api_get({'dataset': 'TaiwanStockPrice', 'data_id': sid, 'start_date': d, 'end_date': d}, token)
            v = [x for x in (j.get('data') or []) if x.get('close')]
            pxs[sid] = float(v[-1]['close']) if v else None
        except Exception:  # noqa
            pxs[sid] = None
        return pxs[sid]
    pos = st['pos']
    for sid, p in pos.items():   # 1) 用今天收盤價重算市值
        c = close(sid)
        if c:
            p['val'] *= c / p['last']; p['last'] = c
    pend = st.get('pend')
    if pend:   # 2) 執行前一次決定的買賣（今天收盤成交）
        for sid in pend.get('sell', []):
            if sid in pos:
                p = pos.pop(sid)
                st['cash'] += p['val'] * (1 - PAPER_COST[1])
                st['trades'].append([p['date'], d, sid, round((p['last'] / p['entry'] - 1) * 100, 2)])
        buys = [x for x in pend.get('buy', []) if x not in pos and close(x)]
        names = list(pos) + buys
        if buys and names:
            nav = st['cash'] + sum(p['val'] for p in pos.values())
            tgt = nav * min(1 / len(names), U.HOT_CAP / 100)
            for sid in list(pos):   # 調回等權
                dv = tgt - pos[sid]['val']
                st['cash'] -= dv + abs(dv) * (PAPER_COST[0] if dv > 0 else PAPER_COST[1]); pos[sid]['val'] = tgt
            for sid in buys:
                c = close(sid)
                st['cash'] -= tgt * (1 + PAPER_COST[0])
                pos[sid] = dict(val=tgt, entry=c, last=c, date=d)
    nav = st['cash'] + sum(p['val'] for p in pos.values())
    # 3) 依今天訊號決定下一個交易日的買賣
    due = bool(sig.get('due')) if due is None else bool(due)
    hot, att = list(sig.get('hot') or []), set(sig.get('att') or [])
    hits = (sig.get('hits5') if sig.get('keep_by') == 'hits5' else None) or sig.get('hits') or {}   # 2026-12-30 續抱看近5日平均命中
    held = list(pos)
    stops = [x for x in held if pos[x]['last'] / pos[x]['entry'] - 1 <= -U.HOT_STOP / 100 and x not in att]
    ban = set() if due else set(st.get('ban') or [])
    ban |= set(stops)
    if due:
        tgt = hot[:U.HOT_N]
        keep = [x for x in held if x not in stops and (x in tgt or hits.get(x, 0) >= U.HOT_KEEP or x in att)]
    else:
        keep = [x for x in held if x not in stops]
    sell = [x for x in held if x not in keep]
    buy = [] if sig.get('nobuy') else [x for x in hot if x not in keep and x not in ban][:max(0, U.HOT_N - len(keep))]
    st['pend'] = dict(sell=sell, buy=buy, keep=keep, stops=stops)
    st['ban'] = sorted(ban)
    prev = st['hist'][-1][1] if st['hist'] else 100.0
    st['hist'].append([d, round(nav, 4)])
    st['hist'] = st['hist'][-400:]
    if save:
        with open(path, 'w', encoding='utf-8') as f:
            json.dump(st, f, ensure_ascii=False)
    st['_day'] = (nav / prev - 1) * 100
    return st


# ── 2026-12-31 實盤監控（統計學變點偵測）：把模擬淨值跟回測分布比對，及早發現策略失效
#   ① 各天期報酬百分位：近 20／60／120／250 個交易日報酬，低於回測（已保守每年扣幾點）的第 5 百分位 → 🟡、第 1 百分位 → 🔴
#   ② CUSUM：每天累加「(回測日均報酬 − 今天報酬) ÷ 回測日標準差 − 0.1」，低於 0 歸零；累計 >21 → 🟡、>28 → 🔴（模擬校準：策略正常時一年誤報約 5%／1%；持續落後的早期警訊，但日報酬雜訊大、偵測力有限）
#   出現 🔴 不代表一定失效（回測本身有 1% 機率），但連續數週 🔴 就該停下來檢查
MON_TAB = {
    'TW_B3': dict(mu=0.00108, sd=0.0151, h={20: (-11.5, -8.4, 1.4), 60: (-16.0, -11.2, 4.8), 120: (-12.3, -9.0, 10.6), 250: (-11.0, -2.4, 26.3)}),
    'US_X2': dict(mu=0.0010, sd=0.0175, h={20: (-16.4, -9.8, 1.7), 60: (-19.1, -14.5, 4.2), 120: (-22.3, -14.3, 9.8), 250: (-22.9, -15.8, 21.7)}),
    'US_Y': dict(mu=0.00074, sd=0.0116, h={20: (-12.9, -7.0, 1.5), 60: (-16.7, -9.9, 4.2), 120: (-22.2, -10.7, 7.8), 250: (-25.6, -17.3, 16.0)}),
}


def monitor_html(hist, key, label):
    """hist＝[[日期, 淨值], …]；回傳一行監控結果 HTML（資料不足 20 天只顯示 CUSUM）"""
    T = MON_TAB.get(key)
    if not T or not hist or len(hist) < 2:
        return ''
    nav = [float(x[1]) for x in hist]
    parts, worst = [], 0
    for h, (p1, p5, p50) in T['h'].items():
        if len(nav) <= h:
            continue
        r = (nav[-1] / nav[-1 - h] - 1) * 100
        lv = 2 if r < p1 else (1 if r < p5 else 0)
        worst = max(worst, lv)
        parts.append(f"{h}日 {r:+.1f}%（回測中位 {p50:+.1f}%、5% 底線 {p5:+.1f}%）{'🔴' if lv == 2 else '🟡' if lv == 1 else '✅'}")
    s = 0.0
    for a, b in zip(nav[:-1], nav[1:]):
        s = max(0.0, s + (T['mu'] - (b / a - 1)) / T['sd'] - 0.1)
    lv = 2 if s > 28 else (1 if s > 21 else 0)
    worst = max(worst, lv)
    parts.append(f"CUSUM {s:.1f}{'🔴' if lv == 2 else '🟡' if lv == 1 else '✅'}（>21 黃、>28 紅）")
    icon = '🔴 明顯落後回測，請檢查' if worst == 2 else ('🟡 落後回測，持續觀察' if worst == 1 else '✅ 正常')
    return (f"<br>📡 <b>{label}實盤監控：{icon}</b>｜" + '｜'.join(parts)
            + ("<br><span style='color:#888'>（未滿 20 個交易日，只看 CUSUM）</span>" if len(nav) <= 20 else ''))


PAPER3 = os.path.join(STATE, 'bplan_paper3.json')
PICK_TRACK = os.path.join(STATE, 'pick_track.json')   # 2027-01-02 每日名單事後追蹤
TRACK_H = (5, 10, 20)


def _close_on(sid, d, token, cache):
    if sid in cache:
        return cache[sid]
    try:
        j = U.api_get({'dataset': 'TaiwanStockPrice', 'data_id': sid, 'start_date': d, 'end_date': d}, token)
        v = [x for x in (j.get('data') or []) if x.get('close')]
        cache[sid] = float(v[-1]['close']) if v else None
    except Exception:  # noqa
        cache[sid] = None
    return cache[sid]


def track_update(d, lists, token, pxs):
    """2027-01-02 每日名單事後追蹤：每天把各方案選出的名單記下收盤價，之後第 5／10／20 個交易日記錄報酬與加權指數同期報酬。
    lists＝{方案: [代號…]}；只追蹤「選出來的名單」本身，跟模擬淨值（實際照規則換股）分開看"""
    st = json.load(open(PICK_TRACK, encoding='utf-8')) if os.path.exists(PICK_TRACK) else dict(last='', e=[])
    if st['last'] >= d:
        return st
    cache = dict(pxs or {})
    tx = _close_on('TAIEX', d, token, cache)
    for e in st['e']:   # 1) 舊名單：交易日數 +1，到 5／10／20 日就記錄
        if len(e['o']) == len(TRACK_H):
            continue
        e['a'] += 1
        for h in TRACK_H:
            if str(h) not in e['o'] and e['a'] >= h:
                c = _close_on(e['s'], d, token, cache)
                if c and e['p']:
                    e['o'][str(h)] = [round((c / e['p'] - 1) * 100, 2), round((tx / e['b'] - 1) * 100, 2) if tx and e.get('b') else None]
                elif e['a'] >= h + 5:
                    e['o'][str(h)] = [None, None]   # 停牌等：放棄
    for k, ids in lists.items():   # 2) 今天的名單
        for sid in ids or []:
            c = _close_on(str(sid), d, token, cache)
            if c:
                st['e'].append(dict(d=d, k=k, s=str(sid), p=c, b=tx, a=0, o={}))
    st['e'] = st['e'][-8000:]
    st['last'] = d
    with open(PICK_TRACK, 'w', encoding='utf-8') as f:
        json.dump(st, f, ensure_ascii=False, separators=(',', ':'))
    return st


def track_html(st, bench='加權指數'):
    if not st or not st.get('e'):
        return ''
    rows = []
    for k in dict.fromkeys(e['k'] for e in st['e']):
        es = [e for e in st['e'] if e['k'] == k]
        cells = []
        for h in TRACK_H:
            v = [e['o'][str(h)] for e in es if str(h) in e['o'] and e['o'][str(h)][0] is not None]
            if v:
                r = [x[0] for x in v]; ex = [x[0] - x[1] for x in v if x[1] is not None]
                cells.append(f"{sum(r) / len(r):+.1f}%／勝率 {sum(1 for x in r if x > 0) / len(r):.0%}"
                             + (f"／超額 {sum(ex) / len(ex):+.1f}%" if ex else '') + f"（{len(v)}筆）")
            else:
                cells.append('—')
        n_open = sum(1 for e in es if len(e['o']) < len(TRACK_H))
        rows.append(f"<tr><td>{k}</td><td>{len(set(e['d'] for e in es))} 天／{len(es)} 檔次（追蹤中 {n_open}）</td>" + ''.join(f'<td>{c}</td>' for c in cells) + '</tr>')
    return ("<h3>📈 每日名單事後追蹤</h3><p style='color:#888'>每天選出的名單，之後第 5／10／20 個交易日的平均報酬、勝率、相對" + bench +
            "的超額（不是模擬淨值：同一檔連續被選會重複計算）。用來檢查選股本身有沒有失效。</p>"
            "<table border=1 cellspacing=0 cellpadding=3><tr><th>方案</th><th>樣本</th><th>5日</th><th>10日</th><th>20日</th></tr>" + ''.join(rows) + '</table>')


def paper3_update(d, sig, token):
    """2026-12-30 B方案三份版模擬淨值：A/B/C 三份各自照 B方案規則跑（各自檢查日），合計淨值＝三份平均；
    再疊加波動目標：用「未減碼」的合計淨值近 20 日年化波動，持股比例＝min(1, 25%÷波動)，變動 <10% 不調，減碼部分放現金（調整扣個股平均成本）。
    算出的持股比例 vscale 寫回訊號檔，永豐下單工具照這個比例下單"""
    st = json.load(open(PAPER3, encoding='utf-8')) if os.path.exists(PAPER3) else dict(start=d, tr={}, base=[], hist=[], scale=1.0)
    if st['hist'] and st['hist'][-1][0] >= d:
        return st
    pxs = dict(sig.get('price') or {}); due = sig.get('due_tr') or {}
    navs = {}
    for k in BPLAN_TR:
        sub = st['tr'].get(k) or dict(start=d, cash=100.0, pos={}, pend=None, ban=[], hist=[], trades=[])
        tmp = os.path.join(STATE, f'_p3_{k}.json')
        json.dump(sub, open(tmp, 'w', encoding='utf-8'), ensure_ascii=False)
        sub = paper_update(d, sig, token, path=tmp, due=due.get(k, False), pxs=pxs, save=False)
        os.remove(tmp)
        sub.pop('_day', None); st['tr'][k] = sub; navs[k] = sub['hist'][-1][1]
    base = sum(navs.values()) / len(navs)                          # 未減碼的合計淨值
    prev_base = st['base'][-1][1] if st['base'] else 100.0
    rb = base / prev_base - 1
    s0 = st.get('scale', 1.0)
    nav0 = st['hist'][-1][1] if st['hist'] else 100.0
    nav = nav0 * (1 + s0 * rb)                                      # 實際淨值＝昨天的持股比例 × 今天的報酬
    st['base'].append([d, round(base, 4)]); st['base'] = st['base'][-60:]
    rets = [b / a - 1 for (_, a), (_, b) in zip(st['base'][:-1], st['base'][1:])][-20:]
    vol = (sum((x - sum(rets) / len(rets)) ** 2 for x in rets) / max(1, len(rets) - 1)) ** 0.5 * 250 ** 0.5 if len(rets) >= 10 else None
    want = min(1.0, BPLAN_VT / vol) if vol else 1.0
    s1 = want if abs(want - s0) >= BPLAN_VT_BAND else s0
    nav *= 1 - abs(s1 - s0) * (PAPER_COST[0] + PAPER_COST[1]) / 2
    st.update(scale=round(s1, 4), vol=vol)
    st['hist'].append([d, round(nav, 4)]); st['hist'] = st['hist'][-400:]
    with open(PAPER3, 'w', encoding='utf-8') as f:
        json.dump(st, f, ensure_ascii=False)
    st['_day'] = (nav / nav0 - 1) * 100
    try:   # 持股比例寫回訊號檔（下單工具用）
        fp = os.path.join(STATE, f'bplan_{d}.json'); j = json.load(open(fp, encoding='utf-8'))
        j.update(vscale=st['scale'], vol=vol); json.dump(j, open(fp, 'w', encoding='utf-8'), ensure_ascii=False)
    except Exception as ex:  # noqa
        log('⚠️ vscale 寫回訊號檔失敗：', ex)
    return st


def build_report(cands, pool, K, token, d):
    R = dict(d=d, n_all=len(pool) + len(cands), n_cand=len(cands))
    df = safe(lambda: U.summary_frame(cands, dict(rev=True, pxyoy=True, inst=True, pe=True), K, None), pd.DataFrame(), '摘要表')
    ml = safe(lambda: U.market_panel_lines(pool + cands, K)[0], [], '大盤溫度計')
    R['market'] = [str(x).replace('**', '') for x in ml]
    hp = ha = None
    ex = set()
    if df is not None and len(df):
        hp, ha = safe(lambda: U.hot_picks(df), (None, None), '🔥B方案')
        if ha is not None and len(ha):
            ex = safe(lambda: U.eps_loss_ids(list(ha['股票'].astype(str))[:12], token, {}), set(), 'EPS／現金流排除')
            if ex:
                hp, ha = U.hot_picks(df, excl=ex)
                R['excl'] = '、'.join(sorted(ex))
    sp = None   # 2026-12-21 ⚡短線副策略：命中≥10 前5檔（同樣排除 EPS／現金流不合格）
    if df is not None and len(df):
        sp = safe(lambda: U.hot_picks(df, k=U.SHORT_N, th=U.SHORT_MIN, excl=ex or None)[0], None, '⚡短線')
    R['short'] = sp[[c for c in SHOW if c in sp.columns]] if sp is not None and len(sp) else pd.DataFrame()
    R['short_ids'] = [str(x) for x in sp['股票'] if pd.notna(x)] if sp is not None and len(sp) else []
    r5 = safe(lambda: U.taiex_r5(token, {}), None, '加權指數5日')
    R['nobuy'] = r5 is not None and r5 <= -U.HOT_MKT_DROP
    R['r5'] = r5
    n = len(hp) if hp is not None else 0
    w = U.hot_weight(n, False)
    R['hot_n'], R['hot_w'], R['hot_all'] = n, w, (len(ha) if ha is not None else 0)
    R['hot'] = hp[[c for c in SHOW if c in hp.columns]] if n else pd.DataFrame()
    pm = safe(lambda: U.monthly_picks(df)[0], None, '本月建議組合') if df is not None and len(df) else None
    R['main20'] = pm[[c for c in SHOW if c in pm.columns]] if pm is not None and len(pm) else pd.DataFrame()
    R['cands'] = df[[c for c in SHOW if c in df.columns]] if df is not None and len(df) else pd.DataFrame()
    R['revh'] = safe(lambda: U.rev_high_watch(cands, df), pd.DataFrame(), '營收創新高名單')   # 2026-12-13
    al, R['alert_err'] = safe(lambda: fetch_alerts(d), ({}, ['抓取失敗']), '注意／處置股')   # 2026-12-20
    R['alerts'] = al

    def _tag(t):
        if t is None or not len(t) or '股票' not in t.columns:
            return t
        t = t.copy()
        t.insert(2 if '名稱' in t.columns else 1, '注意／處置', t['股票'].astype(str).map(lambda x: al.get(x, {}).get('txt', '')))
        return t
    for k in ('hot', 'short', 'main20', 'cands'):
        R[k] = _tag(R[k])
    _ids = [str(x) for x in (ha['股票'] if ha is not None and len(ha) else [])]
    R['alert_hot'] = [f"{x} {al[x]['txt']}" for x in _ids if x in al]
    R['vq_hot'] = [f"{r['股票']} {r.get('名稱', '')}（量比 {r.get('量比')}）" for _, r in (ha.iterrows() if ha is not None and len(ha) else []) if r.get('🫧量縮未多排') == '🫧']   # 2026-12-21
    try:   # 2026-12-21 背景資訊：台積電近60日比全市場平均多漲（不影響買賣）
        _r60 = {str(x.get('stockId')): (x.get('row') or {}).get('ret60') for x in list(pool) + list(cands)}
        _v = [v for v in _r60.values() if isinstance(v, (int, float)) and abs(v) < 500]
        R['tsmc_gap'] = (_r60.get('2330') - sum(_v) / len(_v), _r60.get('2330'), sum(_v) / len(_v), len(_v)) if isinstance(_r60.get('2330'), (int, float)) and len(_v) > 100 else None
    except Exception as ex:  # noqa
        R['tsmc_gap'] = None
    R['ma20_hot'] = [f"{r['股票']} {r.get('名稱', '')} {r['月線位置']}" for _, r in (ha.iterrows() if ha is not None and len(ha) else []) if str(r.get('月線位置', '')).startswith('🟢')]   # 2026-12-21
    _pv = PREV_TD.get(d)
    R['chk'], R['chk_txt'] = check_day_info(dt.date.fromisoformat(d), dt.date.fromisoformat(_pv) if _pv else None)
    _dd = dt.date.fromisoformat(d); _pp = dt.date.fromisoformat(_pv) if _pv else _dd - dt.timedelta(days=3 if _dd.weekday() == 0 else 1)
    R['due_tr'] = {k: _due(_dd, _pp, v) for k, v in BPLAN_TR.items()}   # 2026-12-30 三份各自的檢查日
    _sig = safe(lambda: write_bplan(d, df, ha, R), None, 'B方案下單訊號檔')   # 2026-12-16 給永豐 Shioaji 下單工具用
    R['paper'] = safe(lambda: paper_update(d, _sig, token), None, 'B方案模擬淨值') if _sig else None   # 2026-12-27
    R['paper3'] = safe(lambda: paper3_update(d, _sig, token), None, 'B方案三份版模擬淨值') if _sig else None   # 2026-12-30
    R['track'] = safe(lambda: track_update(d, {'🔥B方案建議持股': [str(x) for x in hp['股票']] if n else [],
                                              '⚡短線（命中≥10）': R.get('short_ids') or []}, token, (_sig or {}).get('price')), None, '每日名單追蹤')   # 2027-01-02
    if n:
        names = '、'.join(f"{r['股票']} {r['名稱']}（命中{U._hitn(r.get('S+W命中數'))}）" for _, r in hp.iterrows())
        R['head'] = f'🔥 {n} 檔，每檔 {w:g}%，現金 {100 - n * w:.0f}%'
        R['hot_txt'] = names
    else:
        R['head'] = f'🔥 沒有命中≥{U.HOT_MIN} → 空位持現金'
        R['hot_txt'] = ''
    if R['nobuy']:
        R['head'] += '｜⛔ 大盤5日急跌，今天不買新股'
    R['head'] += f"｜⚡短線 {len(R.get('short_ids') or [])} 檔"   # 2026-12-21
    return R


def html_report(R):
    css = ('<style>body{font-family:-apple-system,"Noto Sans TC",sans-serif;font-size:14px}'
           'table{border-collapse:collapse;margin:6px 0 14px}td,th{border:1px solid #ccc;padding:3px 8px;font-size:13px}'
           'th{background:#f3f3f3}h3{margin:16px 0 4px}</style>')
    tb = lambda df: df.to_html(index=False, border=0, na_rep='', float_format=lambda x: f'{x:,.2f}') if df is not None and len(df) else '<p>（無）</p>'
    r5 = f"加權指數近5日 {R['r5']:+.1f}%" if R.get('r5') is not None else '加權指數5日：抓取失敗'
    s = css + f"<h2>{R['head']}</h2>"
    if R['hot_txt']:
        s += f"<p><b>{R['hot_txt']}</b>" + (f"（命中≥{U.HOT_MIN} 共 {R['hot_all']} 檔，取前 {U.HOT_N}）" if R['hot_all'] > U.HOT_N else '') + '</p>'
    s += f"<p>{R['chk_txt']}<br>{r5}" + (f"（跌超過 {U.HOT_MKT_DROP}%：今天不買新股，續抱／賣出照常）" if R['nobuy'] else '') + '</p>'
    if R.get('excl'):
        s += f"<p>⛔ 已排除（最新季虧損或連2季營業現金流為負）：{R['excl']}</p>"
    s += f"<p style='color:#888'>B方案／⚡短線只列 20日均成交金額 ≥{U.HOT_LIQ_MIN * 1e4:,.0f} 萬的股票（與回測範圍一致）</p>"
    if R.get('alert_hot'):   # 2026-12-20
        s += "<p>🚨 命中≥8 名單裡的注意／處置股：" + '；'.join(R['alert_hot']) + "<br><span style='color:#888'>處置股照規則買賣（2017–2026 回測：B方案前5名裡的處置股 20日平均 +10.3%，比其他股 +5.3% 好，不要排除）。2026-08-10 新制：處置期間 5 個營業日、約每 2 分鐘撮合一次，13:20 照常下單即可；變更交易方法／分盤集合競價的處置股約每 10～60 分鐘才撮合，要提早到 12:30～13:00 下單。<b>第二次處置：買賣都要先預收款券／圈存</b>（先跟永豐辦好，否則委託會被退回）；第一次處置單筆 10 張或當日累計 30 張以上也要預收</span></p>"
    if R.get('alert_err'):
        s += "<p style='color:#888'>（注意／處置股資料部分抓取失敗：" + '；'.join(R['alert_err'])[:200] + '）</p>'
    if R.get('ma20_hot'):   # 2026-12-21
        s += "<p>🟢 命中≥8 且在月線下（急跌後反轉，2017–2026 共124筆：20日平均 +17～26%、勝率 85～95%，樣本少、多在大跌後出現）：" + '；'.join(R['ma20_hot']) + "</p>"
    if R.get('tsmc_gap'):   # 2026-12-21
        g, t, m, n = R['tsmc_gap']
        s += (f"<p>📐 台積電近60日 {t:+.1f}%、全市場平均 {m:+.1f}%（{n} 檔）→ 台積電多漲 <b>{g:+.1f}%</b>"
              + ("（台積電明顯領先，B方案可能暫時落後大盤）" if g > 14 else "") +
              "<br><span style='color:#888'>只當背景資訊：回測 2015～2026 用這個數字減碼 B方案反而更差（台積電強時 B方案有時落後、有時大贏），配置維持 B方案50%＋短線50%</span></p>")
    if R.get('vq_hot'):   # 2026-12-21
        s += "<p>🫧 命中≥8 裡「量縮（量比<0.87）、還沒形成多頭排列（收盤>5>20>60日線）」：" + '；'.join(R['vq_hot']) + "<br><span style='color:#888'>2017–2026 回測 200 筆：20日中位數 +12.3%、勝率 75%、跌超過15% 只有 9%（多集中在 2026，只當參考；B方案規則不變，同分或想多買一檔時可優先考慮）</span></p>"
    pp = R.get('paper')
    if pp and pp.get('hist'):   # 2026-12-27 B方案模擬淨值
        nav = pp['hist'][-1][1]; pe = pp.get('pend') or {}
        hold = '、'.join(f"{k}（{(v['last'] / v['entry'] - 1) * 100:+.1f}%）" for k, v in pp['pos'].items()) or '無（現金）'
        s += (f"<p>📒 <b>B方案模擬淨值</b>（{pp['start']} 起＝100，照規則模擬、不下單、未扣滑價）：<b>{nav:.2f}</b>"
              f"（今天 {pp.get('_day', 0):+.2f}%，累計 {nav - 100:+.1f}%，已結束 {len(pp['trades'])} 筆）<br>持股：{hold}"
              + (f"<br>下一個交易日收盤：買 {'、'.join(pe.get('buy') or []) or '－'}；賣 {'、'.join(pe.get('sell') or []) or '－'}" if pe else '')
              + "<br><span style='color:#888'>3～6 個月後拿來跟回測比較（回測長期預期年化 25～30%），是目前唯一沒被看過的驗證資料</span></p>")
    p3 = R.get('paper3')
    if p3 and p3.get('hist'):   # 2026-12-30 三份版
        nav = p3['hist'][-1][1]; dt_ = R.get('due_tr') or {}
        s += (f"<p>🧺 <b>B方案三份版</b>（2027-01 起實際操作版；{p3['start']} 起＝100）：<b>{nav:.2f}</b>（今天 {p3.get('_day', 0):+.2f}%，累計 {nav - 100:+.1f}%）"
              f"｜近20日年化波動 {('%.0f%%' % (p3['vol'] * 100)) if p3.get('vol') else '資料不足'} → <b>持股比例 {p3.get('scale', 1) * 100:.0f}%</b>（目標 {BPLAN_VT * 100:.0f}%）")
        for k, v in BPLAN_TR.items():
            sub = p3['tr'].get(k) or {}; pe = sub.get('pend') or {}
            hold = '、'.join(f"{x}（{(y['last'] / y['entry'] - 1) * 100:+.1f}%）" for x, y in (sub.get('pos') or {}).items()) or '現金'
            s += (f"<br>　{k} 份（每月 {v[0]}／{v[1]} 日檢查{'，<b>今天是檢查日</b>' if dt_.get(k) else ''}）：{hold}"
                  + (f"｜下一交易日：買 {'、'.join(pe.get('buy') or []) or '－'}；賣 {'、'.join(pe.get('sell') or []) or '－'}" if pe and (pe.get('buy') or pe.get('sell')) else ''))
        s += monitor_html(p3.get('hist'), 'TW_B3', 'B方案三份版')
        s += "<br><span style='color:#888'>三份各 1/3 資金、各自 5 檔（同一檔可重複）；持股比例套用到三份全部持股。回測 2010–2017 樣本外（檢查日 5/20、2/17、14/29＋近5日平均續抱）：年化約 33%、最大回撤約 −22%（舊單份規則 21.9%／−33%）</span></p>"
    s += '<h3>🔥 建議持股（B方案）</h3>' + tb(R['hot'])
    s += track_html(R.get('track'))   # 2027-01-02
    s += (f"<h3>⚡ 短線副策略（命中≥{U.SHORT_MIN}：明天收盤買、持有{U.SHORT_HOLD}個交易日後收盤賣）</h3>"
          f"<p style='color:#888'>建議資金：B方案 50%、短線 50%；短線資金分 {U.SHORT_SLOTS} 份，每天用 1 份平分買下表（最多 {U.SHORT_N} 檔），沒有就那份放現金；"
          "同一檔若已在 B方案持股也照買（兩邊分開計）。回測 2017～2026（15種檢查日平均）：B方案50%＋短線50% 年化約 66%／回撤約 −27%（B方案單獨 74%／−40%）；2015～2017 樣本外約 10%／−22%</p>") + tb(R.get('short'))
    s += '<h3>📈 營收創24個月新高觀察名單（依多方力道；B方案空手時參考，不是買進訊號）</h3>' + tb(R.get('revh'))
    s += '<h3>大盤溫度計</h3><p>' + '<br>'.join(R['market']) + '</p>'
    s += '<h3>📦 本月建議組合（主力）</h3>' + tb(R['main20'])
    if ERRS:
        s += '<p style="color:#c00">部分項目失敗：' + '；'.join(ERRS) + '</p>'
    s += (f"<p style='color:#888'>全市場分析 {R['n_all']:,} 檔、候選 {R['n_cand']} 檔。換股／停損要看你的持股：把附件「完整進度檔」.json.gz 上傳到 App"
          "「🌐 全市場分批自動跑 → 📁 從進度檔接續／合併」→ 開始（只重跑候選股），再按「🔄 B方案換股檢查」。</p>")
    return s


def send_mail(R, files):
    user, pw = os.environ.get('GMAIL_USER', ''), os.environ.get('GMAIL_APP_PASSWORD', '')
    to = [x.strip() for x in os.environ.get('MAIL_TO', user).split(',') if x.strip()]
    if not (user and pw and to):
        log('❌ 沒設定 GMAIL_USER／GMAIL_APP_PASSWORD／MAIL_TO，不寄信')
        return False
    m = EmailMessage()
    m['Subject'] = f"台股全市場 {R['d']}｜{R['head']}"
    m['From'], m['To'] = user, ', '.join(to)
    m.set_content('請用支援 HTML 的信箱閱讀')
    if R.get('partial'):
        m.add_alternative(f"<h3>{R['head']}</h3>" + ("<p>附件是目前的進度檔。下一次排程會自動接續；如果想先看結果，"
                          "上傳到 App「🌐 全市場分批自動跑 → 📁 從進度檔接續／合併」→ 開始，App 會從斷點接著跑完。</p>" if files else
                          "<p>請到 GitHub → Actions 看這次執行的紀錄；常見原因：FinMind Token 過期或換過、贊助方案到期、FinMind 主機維護。</p>"), subtype='html')
    else:
        m.add_alternative(html_report(R), subtype='html')
    for name, data, mt in files:
        m.add_attachment(data, maintype=mt[0], subtype=mt[1], filename=name)
    with smtplib.SMTP_SSL('smtp.gmail.com', 465, timeout=60) as s:
        s.login(user, pw)
        s.send_message(m)
    log('📧 已寄出 →', ', '.join(to))
    return True


def mail_partial(d, prog, reason):
    """沒跑完（超時／出錯）也把目前的進度檔寄出：上傳到 App 可以手動接著跑"""
    if not os.path.exists(prog):
        return
    with open(prog, 'rb') as fh:
        b = fh.read()
    try:
        n = len(U.fm_ckpt_load(b).get('done') or [])
    except Exception:  # noqa
        n = 0
    R = dict(d=d, head=f'⏸️ 未完成（{reason}，已分析 {n} 檔）', partial=True)
    try:
        send_mail(R, [(f'全市場進度_上市＋上櫃_{d.replace("-", "")}_{n}檔_未完成.json.gz', b, ('application', 'gzip'))])
    except Exception as ex:  # noqa
        log('寄送未完成進度失敗', ex)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--force', action='store_true', help='不檢查交易日／資料是否更新、已寄出也重寄')
    ap.add_argument('--no-mail', action='store_true')
    ap.add_argument('--max-minutes', type=float, default=float(os.environ.get('MAX_MINUTES', 320)))
    ap.add_argument('--chunk', type=int, default=U.FULL_CHUNK)
    ap.add_argument('--per-hour', type=int, default=int(os.environ.get('FINMIND_PER_HOUR', 5400)))
    a = ap.parse_args(argv)
    token = os.environ.get('FINMIND_TOKEN', '').strip()
    if not token:
        log('❌ 沒有 FINMIND_TOKEN')
        return 1
    os.makedirs(STATE, exist_ok=True)
    cleanup()
    install_throttle(a.per_hour)
    now = dt.datetime.now(TPE)
    sess = (now - dt.timedelta(hours=12)).date()   # 預設：台灣 12:00 以前執行算前一個交易日（實際分析日改看 FinMind 最新交易日，見下方）
    d = str(sess)
    log('FinMind 帳號狀態：', finmind_user_info(token))
    # 2026-12-11 先測 FinMind：連不上／Token 失效／額度問題 → 寄警告信＋讓 Actions 顯示紅色失敗（以前會被當成休市日、默默結束）
    try:
        _bars = U.fetch_price('TAIEX', token, 15)
        last = str(_bars[-1]['date'])[:10] if _bars else ''
        if _bars and len(_bars) >= 2:
            PREV_TD[last] = str(_bars[-2]['date'])[:10]
        log(f'FinMind 連線正常，加權指數最新 {last or "（無資料）"}')
    except Exception as ex:  # noqa
        log(f'❌ FinMind 連線失敗：{ex}')
        if not a.no_mail:
            try:
                send_mail(dict(d=d, head=f'❌ FinMind 連線失敗，今天沒跑：{str(ex)[:150]}｜帳號狀態：{finmind_user_info(token)}', partial=True), [])
            except Exception as ex2:  # noqa
                log('警告信也寄不出去', ex2)
        return 1
    # 2026-12-15 GitHub 排程常延遲十幾小時：改成「分析 FinMind 最新的交易日，還沒寄過就跑」，延遲到下午也不會漏掉前一天
    today = now.date()
    if not last:
        log('FinMind 加權指數沒有資料，等下一次排程')
        return 0
    if not a.force and today.weekday() < 5 and dt.time(13, 30) <= now.time() < dt.time(21, 30):
        log(f'今天收盤後資料更新中（股價 14:30～17:30、三大法人 20:00、融資 21:00；FinMind 最新 {last}），21:30 後或下一次排程再跑')
        return 0
    d = last
    prog, done_f, mailed = paths(d)
    if os.path.exists(mailed) and not a.force:
        log(f'{d} 已完成並寄出，不重跑')
        return 0
    log(f'分析交易日：{d}')
    K = U.CONSTANTS()
    if os.path.exists(done_f):
        log('今天已分析完成，重跑候選股產生報告')
        with open(done_f, 'rb') as fh:
            st_ = U.fm_ckpt_load(fh)
        cid = [str(x) for x in st_.get('cand_ids') or []]
        pool = [p for p in st_.get('pool') or [] if str(p.get('stockId')) not in set(cid)]
        cands, pool2 = U.full_market_analyze(cid, token, 180, False, dict(rev=True, pxyoy=True, inst=True, pe=True),
                                             U.VP_DEFAULTS, 0.0, K, U.FULL_CHUNK, log=lambda m: None)
        pool += pool2
    else:
        try:
            cands, pool = analyze(token, d, a.max_minutes, a.chunk, K)
        except Exception as ex:  # noqa
            log('❌ 分析中斷', ex)
            if not a.no_mail:
                mail_partial(d, prog, f'出錯：{str(ex)[:60]}')
            raise
        except TimeBudget:
            if not a.no_mail:
                mail_partial(d, prog, '時間用完，下次排程接續')
            log(f'⏸️ 時間用完（>{a.max_minutes:.0f} 分），進度已存，下次排程接續')
            return 0
    R = build_report(cands, pool, K, token, d)
    log(R['head'], '｜', R['chk_txt'])
    xls = U.sheets_to_xlsx([('🔥B方案', R['hot']), ('本月建議主力', R['main20']), ('📈營收創新高', R.get('revh') if R.get('revh') is not None else pd.DataFrame()), ('候選股', R['cands'])])
    with open(done_f, 'rb') as fh:
        ck = fh.read()
    files = [(f'台股全市場_{d}.xlsx', xls, ('application', 'vnd.openxmlformats-officedocument.spreadsheetml.sheet')),
             (f'全市場進度_上市＋上櫃_{d.replace("-", "")}_{R["n_all"]}檔_完整.json.gz', ck, ('application', 'gzip'))]
    os.makedirs(os.path.join(HERE, 'out'), exist_ok=True)
    for n, b, _ in files:
        with open(os.path.join(HERE, 'out', n), 'wb') as fh:
            fh.write(b)
    if a.no_mail:
        return 0
    if send_mail(R, files):
        with open(mailed, 'w') as fh:
            fh.write(now.isoformat())
    return 0


if __name__ == '__main__':
    sys.exit(main())
