# 台股回測第 N 段（環境變數 SEG；上市＋上櫃，最低20日均成交金額 500 萬），評估日固定以 2026-12-24 為「今天」推算，可分多次接續
import os, sys, time, json, types, threading, datetime as _d
import pandas as pd
sys.path.insert(0, '.')
FIX = _d.date(2026, 12, 24)
class FD(_d.date):
    @classmethod
    def today(cls): return FD(FIX.year, FIX.month, FIX.day)
import stock_analyzer_poc as U
U.dt = types.SimpleNamespace(**{k: getattr(_d, k) for k in dir(_d) if not k.startswith('__')}); U.dt.date = FD
tok = os.environ['FINMIND_TOKEN']
SEG = int(os.environ['SEG']); OUT = f'data/bt{SEG}'; os.makedirs(OUT, exist_ok=True)
PROG, FINAL = f'{OUT}/prog.csv.gz', f'{OUT}/回測原始紀錄_第{SEG}段_liq500.csv.gz'
log = lambda *a: print(time.strftime('%H:%M:%S'), *a, flush=True)
if os.path.exists(FINAL):
    log('已完成，不再執行'); open(f'{OUT}/DONE', 'w').write('1'); sys.exit(0)
import requests
try:
    j = requests.get('https://api.web.finmindtrade.com/v2/user_info', params={'token': tok}, timeout=30).json()
    log('FinMind 帳號：', {k: j.get(k) for k in ('level_title', 'api_request_limit_hour', 'user_count')})
    lim = int(j.get('api_request_limit_hour') or 600)
except Exception as e:
    log('user_info 失敗', e); lim = 600
PER = max(300, int(lim * 0.8))
_orig = U.api_get; _lk = threading.Lock(); _last = [0.0]; gap = 3600.0 / PER; N = [0]
def api_get(params, token, timeout=30):
    w8 = 0
    while True:
        with _lk:
            w = _last[0] + gap - time.time()
            if w > 0: time.sleep(w)
            _last[0] = time.time()
        N[0] += 1
        try:
            return _orig(params, token, timeout)
        except U.FinMindQuotaError:
            if w8 >= 70 * 60: raise
            time.sleep(60); w8 += 60
U.api_get = api_get
def blocked():
    n = _d.datetime.utcnow()
    return n.weekday() < 5 and (n.hour > 17 or (n.hour == 17 and n.minute >= 30))
if blocked():
    log('現在是台股日報時段（平日 UTC 17:30～24:00），不跑'); sys.exit(0)
T0 = time.time(); BUDGET = float(os.environ.get('BUDGET_MIN', 320)) * 60
K = U.CONSTANTS(); univ = K['TWSE_LIST'] + K['TPEX_LIST']
SEGNAME = [o for o in U.BT_SEG_OPTIONS if f'第{SEG}段' in o][0]
off = (U.BT_SEG_OPTIONS.index(SEGNAME) - 1) * U.BT_SEG_MONTHS
prior, start = None, 0
if os.path.exists(PROG):
    prior, m = U.bt_ck_load(PROG); start = int(m['done'])
meta0 = dict(v=1, seg=SEGNAME, label=f'第{SEG}段', months=6, off=off, univ='上市+上櫃', ids=None, total=len(univ),
             date=str(FIX), opts=dict(div=True, inst=True, pe=True, fq=True, chip2=True, liq=500))
log(f'段 off={off} 個月，股票 {len(univ)} 檔，從第 {start + 1} 檔開始，節流 {PER}/小時')
def save(frames, n):
    data = U.bt_ck_bytes(frames, dict(meta0, done=n))
    if data:
        open(PROG + '.tmp', 'wb').write(data); os.replace(PROG + '.tmp', PROG)
def on_part(k, parts, n, total, frames):
    save(frames, n); log(f'進度 {n}/{total}，API {N[0]} 次，{(time.time() - T0) / 60:.0f} 分')
df, stt = U.run_backtest(tok, univ, 6, True, True, 500 * 10000, U.VP_DEFAULTS, delay=0, end_offset_months=off,
                         include_pe=True, include_chip2=True, include_fq=True, start_at=start, prior=prior, on_part=on_part, parts=40,
                         should_stop=lambda: time.time() - T0 > BUDGET or blocked(),   # 進入台股日報時段（平日 UTC 17:30～24:00）就存檔結束，下次再接
 max_quota_wait=24 * 3600)
log('結果', {k: v for k, v in stt.items() if k != 'top_fail'}, stt.get('top_fail'))
n = int(stt.get('done_n') or 0)
if n >= len(univ):
    data = U.bt_ck_bytes([U.frame_arrays(df)], dict(meta0, done=n))
    open(FINAL, 'wb').write(U.bt_csv_gz(df)); open(f'{OUT}/DONE', 'w').write('1')
    if os.path.exists(PROG): os.remove(PROG)
    log('✅ 全段完成', len(df), '筆')
elif len(df):
    save([U.frame_arrays(df)], n); log('⏸ 本次到', n, '檔，下一輪接續')
