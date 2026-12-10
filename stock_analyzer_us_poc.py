# -*- coding: utf-8 -*-
# ════════════════════════════════════════════════════════════════════
#  US技術分析全攻略 · 美股評分系統（Streamlit 版，POC 分價量表）
#  由 stock_analyzer_us_poc.html（美股 HTML 版）移植；技術指標、型態辨識、評分、回測統計
#  跟台股 PY 版完全同一套引擎（已逐點比對過 JS 原始邏輯）。資料來源：Financial Modeling Prep。
#
#  跟台股版的差異：
#   - 大盤＝SPY；可選「類股狀態濾網」（FMP sector → SPDR 11 檔類股 ETF 站上/跌破 20/60 日均線）。
#   - 營收用季報：近3季營收 YoY/QoQ、近3季均價 YoY；條件旗標用「近1季」乖離度／均價YoY。
#   - 沒有三大法人資料；多了「分析師評等／目標價／內部人交易」面板。
#   - 分價量表：2026-09-27 美股回測四個訊號單獨都沒有超額報酬，不當組合搜尋條件
#     （USE_VP_FLAGS_US=False；訊號仍顯示在表格與回測統計）。
#   - 夜星、母子懷抱(高檔)視為「高檔強勢整理」（美股「夜星剛形成」20日同日超額+6.6%、t=4.5）。
#   - 指定組合：S＝選股型（2023-10～2026-09 美股三年六段回測）／#＝高勝率（標⏱為擇時型）／M＝高標股。
#   - HTML 版回測的「近1季YoY乖離度」抓營收時參數順序寫反（實際抓不到資料），PY 版已修正。
#
#  執行方式：
#      pip install streamlit plotly pandas numpy requests openpyxl
#      streamlit run stock_analyzer_us_poc.py
#  每日自動追蹤命中組合（排程用，不開介面）：
#      python stock_analyzer_us_poc.py daily --list sp500 --token 你的FMP_API_Key
# ════════════════════════════════════════════════════════════════════
import bisect
import math
import re
import gc
import json
import time
import io
import os
import datetime as dt
from itertools import combinations

import numpy as np
import pandas as pd
try:   # pandas 2.x：開啟 Copy-on-Write，改欄位時不必整張表複製（pandas 3 預設就是）
    pd.set_option('mode.copy_on_write', True)
except Exception:  # noqa
    pass
import requests

# ────────────────────────────────────────────────────────────────────
#  JS 相容小工具
# ────────────────────────────────────────────────────────────────────
def js_round(x):
    """JS Math.round（.5 一律進位），Python round 是銀行家捨入，結果會不同"""
    return int(math.floor(x + 0.5))


def fnum(v, d=1):
    return '--' if v is None or (isinstance(v, float) and math.isnan(v)) else f'{v:.{d}f}'


def isnum(v):
    return v is not None and not (isinstance(v, float) and math.isnan(v))


# ────────────────────────────────────────────────────────────────────
#  K 棒資料 + 技術指標（全部是「因果」算法：第 i 根的值只用到第 i 根以前的資料，
#  所以回測時整條序列算一次，任何評估點直接取用，不會偷看未來）
# ────────────────────────────────────────────────────────────────────
class Bars:
    __slots__ = ('date', 'open', 'high', 'low', 'close', 'volume', 'n',
                 'ma5', 'ma10', 'ma20', 'ma60', 'macd', 'macdSig', 'macdHist', 'rsi',
                 'bbU', 'bbL', 'vm5', 'vm20', 'kdK', 'kdD', 'kdjK', 'kdjD', 'kdjJ',
                 'plusDI', 'minusDI', 'adx', 'adxr', '_zz', '_good', '_filtered', '_fmap', '_ma100')

    def __init__(self, rows):
        # rows: list of dict(date, open, high, low, close, volume)，已依日期排序
        self.date = [r['date'] for r in rows]
        self.open = [float(r['open']) for r in rows]
        self.high = [float(r['high']) for r in rows]
        self.low = [float(r['low']) for r in rows]
        self.close = [float(r['close']) for r in rows]
        self.volume = [float(r['volume']) for r in rows]
        self.n = len(rows)
        self._zz = None
        self._good = None
        self._filtered = None
        self._fmap = None
        self._ma100 = None
        self._enrich()

    # ── 指標（逐一照 HTML 版的 JS 算法，連浮點運算順序都一致）──
    def _ma(self, arr, p):
        out = [None] * self.n
        for i in range(p - 1, self.n):
            s = 0.0
            for j in range(i - p + 1, i + 1):
                s += arr[j]
            out[i] = s / p
        return out

    def _ema(self, p):
        k = 2 / (p + 1)
        res = []
        e = self.close[0] if self.n else 0
        for i in range(self.n):
            e = self.close[i] if i == 0 else self.close[i] * k + e * (1 - k)
            res.append(e)
        return res

    def _enrich(self):
        n = self.n
        c = self.close
        self.ma5, self.ma10, self.ma20, self.ma60 = (self._ma(c, 5), self._ma(c, 10),
                                                     self._ma(c, 20), self._ma(c, 60))
        # MACD(12,26,9)
        e12, e26 = self._ema(12), self._ema(26)
        dif = [e12[i] - e26[i] for i in range(n)]
        k = 2 / 10
        sig = []
        s = dif[0] if n else 0
        for i in range(n):
            s = dif[i] if i == 0 else dif[i] * k + s * (1 - k)
            sig.append(s)
        self.macd = dif
        self.macdSig = sig
        self.macdHist = [dif[i] - sig[i] for i in range(n)]
        # RSI(14)
        p = 14
        rsi = [None] * n
        if n > p:
            ag = al = 0.0
            for i in range(1, p + 1):
                d = c[i] - c[i - 1]
                if d > 0:
                    ag += d
                else:
                    al += abs(d)
            ag /= p
            al /= p
            rsi[p] = 100 - 100 / (1 + ag / (al or 0.001))
            for i in range(p + 1, n):
                d = c[i] - c[i - 1]
                ag = (ag * (p - 1) + (d if d > 0 else 0)) / p
                al = (al * (p - 1) + (abs(d) if d < 0 else 0)) / p
                rsi[i] = 100 - 100 / (1 + ag / (al or 0.001))
        self.rsi = rsi
        # 布林通道(20,2)
        self.bbU = [None] * n
        self.bbL = [None] * n
        for i in range(19, n):
            m = self.ma20[i]
            s = 0.0
            for j in range(i - 19, i + 1):
                s += (c[j] - m) * (c[j] - m)
            sd = math.sqrt(s / 20)
            self.bbU[i] = m + 2 * sd
            self.bbL[i] = m - 2 * sd
        self.vm5 = self._ma(self.volume, 5)
        self.vm20 = self._ma(self.volume, 20)
        self.kdK, self.kdD, _ = self._kdj(9, 3, 3)
        self.kdjK, self.kdjD, self.kdjJ = self._kdj(6, 3, 3)
        self._dmi(14)

    def _kdj(self, period, kN, dN):
        kA, dA, jA = [], [], []
        pk = pd_ = 50.0
        for i in range(self.n):
            if i < period - 1:
                kA.append(None); dA.append(None); jA.append(None)
                continue
            lo = min(self.low[i - period + 1:i + 1])
            hi = max(self.high[i - period + 1:i + 1])
            rsv = 50 if hi == lo else (self.close[i] - lo) / (hi - lo) * 100
            if kN == 3 and dN == 3 and period == 9:
                k = pk * 2 / 3 + rsv * 1 / 3
                d = pd_ * 2 / 3 + k * 1 / 3
            else:
                k = pk * (kN - 1) / kN + rsv * 1 / kN
                d = pd_ * (dN - 1) / dN + k * 1 / dN
            kA.append(k); dA.append(d); jA.append(3 * k - 2 * d)
            pk, pd_ = k, d
        return kA, dA, jA

    def _dmi(self, p):
        """Wilder DMI，第 b 根的值＝把資料截到第 b 根時 calcDMI() 的回傳值"""
        n = self.n
        self.plusDI = [None] * n
        self.minusDI = [None] * n
        self.adx = [None] * n
        self.adxr = [None] * n
        if n < p + 1:
            return
        pdm, mdm, tr = [], [], []
        h, l, c = self.high, self.low, self.close
        for i in range(1, n):
            up = h[i] - h[i - 1]
            dn = l[i - 1] - l[i]
            pdm.append(up if (up > dn and up > 0) else 0)
            mdm.append(dn if (dn > up and dn > 0) else 0)
            tr.append(max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1])))

        def wsum(arr):
            out = []
            s = 0.0
            for j in range(p):
                s += arr[j]
            out.append(s)
            for j in range(p, len(arr)):
                s = s - s / p + arr[j]
                out.append(s)
            return out

        sTR, sP, sM = wsum(tr), wsum(pdm), wsum(mdm)
        dx = []
        for i in range(len(sTR)):
            pdi = sP[i] / sTR[i] * 100 if sTR[i] else 0
            mdi = sM[i] / sTR[i] * 100 if sTR[i] else 0
            b = i + p
            self.plusDI[b] = pdi
            self.minusDI[b] = mdi
            ss = pdi + mdi
            dx.append(abs(pdi - mdi) / ss * 100 if ss else 0)
        if len(dx) >= p:
            avg = 0.0
            for v in dx[:p]:
                avg += v
            avg /= p
            self.adx[2 * p - 1] = avg
            for k in range(p, len(dx)):
                avg = (avg * (p - 1) + dx[k]) / p
                self.adx[k + p] = avg
        for b in range(3 * p - 1, n):
            if self.adx[b] is not None and self.adx[b - p] is not None:
                self.adxr[b] = (self.adx[b] + self.adx[b - p]) / 2

    # ── 壞資料過濾（型態辨識／圖表用，跟 JS 的 filter 一致）──
    def good(self, i):
        o, h, l, c = self.open[i], self.high[i], self.low[i], self.close[i]
        return (o > 0 and h > 0 and l > 0 and c > 0 and
                all(math.isfinite(x) for x in (o, h, l, c)))

    def filtered(self):
        """回傳 (filteredBars, fmap)：fmap[i] = 原始第 i 根在過濾後序列的位置（壞K棒為 -1）"""
        if self._filtered is None:
            keep = [i for i in range(self.n) if self.good(i)]
            if len(keep) == self.n:
                self._filtered = self
                self._fmap = list(range(self.n))
            else:
                fb = object.__new__(Bars)
                for attr in ('date', 'open', 'high', 'low', 'close', 'volume', 'ma5', 'ma10', 'ma20',
                             'ma60', 'macd', 'macdSig', 'macdHist', 'rsi', 'bbU', 'bbL', 'vm5', 'vm20',
                             'kdK', 'kdD', 'kdjK', 'kdjD', 'kdjJ', 'plusDI', 'minusDI', 'adx', 'adxr'):
                    src = getattr(self, attr)
                    setattr(fb, attr, [src[i] for i in keep])
                fb.n = len(keep)
                fb._zz = None
                fb._good = None
                fb._filtered = fb
                fb._fmap = list(range(fb.n))
                fmap = [-1] * self.n
                for pos, i in enumerate(keep):
                    fmap[i] = pos
                self._filtered = fb
                self._fmap = fmap
        return self._filtered, self._fmap

    # ── 轉折波：狀態機只跑一次，記下每根K棒處理完後的狀態，任何截止點都能 O(1) 重建 ──
    def _build_zz_state(self):
        n = self.n
        start = 0
        while start < n and (self.ma5[start] is None or not self._sane(start)):
            start += 1
        st = {'start': start, 'confirmed': [], 'snap': [None] * n}
        if start >= n:
            self._zz = st
            return
        state = 'above' if self.close[start] >= self.ma5[start] else 'below'
        conf = [(start, self.low[start] if state == 'above' else self.high[start],
                 'L' if state == 'above' else 'H')]
        ext_i = start
        ext_p = self.high[start] if state == 'above' else self.low[start]
        st['snap'][start] = (1, state, ext_i, ext_p)
        for i in range(start + 1, n):
            if self.ma5[i] is not None and self._sane(i):
                if state == 'above':
                    if self.high[i] > ext_p:
                        ext_p, ext_i = self.high[i], i
                    if self.close[i] < self.ma5[i]:
                        conf.append((ext_i, ext_p, 'H'))
                        state = 'below'
                        ext_i, ext_p = i, self.low[i]
                else:
                    if self.low[i] < ext_p:
                        ext_p, ext_i = self.low[i], i
                    if self.close[i] > self.ma5[i]:
                        conf.append((ext_i, ext_p, 'L'))
                        state = 'above'
                        ext_i, ext_p = i, self.high[i]
            st['snap'][i] = (len(conf), state, ext_i, ext_p)
        st['confirmed'] = conf
        self._zz = st

    def _sane(self, i):
        h, l, c, m5 = self.high[i], self.low[i], self.close[i], self.ma5[i]
        if not (h > 0) or not (l > 0) or not (c > 0):
            return False
        if not (math.isfinite(h) and math.isfinite(l) and math.isfinite(c)):
            return False
        if m5 is not None and m5 > 0:
            if l < m5 * 0.4 or h > m5 * 2.5:
                return False
        return True

    def zigzag(self, end):
        """等同 JS buildZigzag(data.slice(0, end+1))，回傳 [(idx, price, type), ...]"""
        if self._zz is None:
            self._build_zz_state()
        st = self._zz
        n = end + 1
        if st['start'] >= n - 1:
            return []
        cnt, state, ext_i, ext_p = st['snap'][end]
        pts = st['confirmed'][:cnt]
        if ext_i != end:
            pts.append((ext_i, ext_p, 'H' if state == 'above' else 'L'))
            pts.append((end, self.close[end], 'L' if state == 'above' else 'H'))
        else:
            pts.append((ext_i, self.close[end], 'H' if state == 'above' else 'L'))
        return pts


# ────────────────────────────────────────────────────────────────────
#  多方力道評分（DMI）
# ────────────────────────────────────────────────────────────────────
def score_dmi(b: Bars, e):
    pdi, mdi, adx, adxr = b.plusDI[e], b.minusDI[e], b.adx[e], b.adxr[e]
    if pdi is None or mdi is None:
        return dict(score=0, max=100, plusDI=None, minusDI=None, adx=None, adxr=None,
                    diPts=0, adxPts=0, adxrPts=0, tdir='資料不足',
                    sigs=[('DMI資料不足（可能資料天數太短）', 'neu')])
    s = pdi + mdi
    dom = pdi / s * 100 if s else 50
    diPts = dom * 0.5
    adxPts = min(adx, 40) / 40 * 30 if adx is not None else 0
    adxrPts = 20 if (adx is not None and adxr is not None and adx > adxr) else 0
    score = js_round(max(0, min(100, diPts + adxPts + adxrPts)))
    bull = pdi > mdi
    tdir = '多頭' if bull else ('空頭' if pdi < mdi else '盤整')
    sigs = [(f"+DI {pdi:.1f}{' > ' if bull else ' < '}-DI {mdi:.1f}（多方力道{'較強' if bull else '較弱'}）",
             'bull' if bull else 'bear')]
    if adx is not None:
        lbl = '趨勢明確' if adx >= 25 else ('趨勢成形中' if adx >= 20 else '盤整')
        sigs.append((f'ADX {adx:.1f}（{lbl}）', 'bull' if adx >= 25 else 'neu'))
    if adx is not None and adxr is not None:
        up = adx > adxr
        sigs.append((f"ADX{'>' if up else '<'}ADXR，趨勢{'轉強' if up else '轉弱'}", 'bull' if up else 'bear'))
    return dict(score=score, max=100, plusDI=pdi, minusDI=mdi, adx=adx, adxr=adxr,
                diPts=diPts, adxPts=adxPts, adxrPts=adxrPts, tdir=tdir, sigs=sigs)


# ────────────────────────────────────────────────────────────────────
#  回後買上漲 8 條件
# ────────────────────────────────────────────────────────────────────
def check_pullback_buy(b: Bars, e):
    C, O, H, L = b.close, b.open, b.high, b.low
    last = e
    prev = e - 1 if e >= 1 else e
    results = []
    allPass = True
    zz = b.zigzag(e)
    zH = [p for p in zz if p[2] == 'H']
    zL = [p for p in zz if p[2] == 'L']

    c1 = False
    if len(zH) >= 2 and len(zL) >= 2:
        c1 = zH[-1][1] > zH[-2][1] and zL[-1][1] > zL[-2][1]
    results.append(dict(label='①趨勢多頭（高高低低）', pass_=c1, required=True, detail=''))
    allPass &= c1

    s0 = max(0, e - 5)
    pbd = list(range(s0, e)) if e >= 1 else []  # data.slice(-6,-1)
    had = False
    for k, i in enumerate(pbd):
        ref = C[pbd[k - 1]] if k > 0 else C[i]
        if C[i] < ref or C[i] < O[i]:
            had = True
            break
    c2 = had and C[last] > C[prev]
    detail2 = ''
    if len(zH) >= 1:
        peak = zH[-1]
        pri = [p for p in zL if p[0] < peak[0]]
        if pri:
            priorLow = pri[-1][1]
            if peak[1] > priorLow:
                plow = min(L[peak[0]:e + 1])
                retr = (peak[1] - plow) / (peak[1] - priorLow)
                grade = '最強' if retr <= 0.382 else '強' if retr <= 0.5 else '弱' if retr <= 0.618 else '回檔過深'
                detail2 = f'回檔幅度{retr * 100:.1f}%（{grade}，費波0.382/0.5/0.618分級）'
    results.append(dict(label='②位置回後上漲（近期有回檔，今轉上）', pass_=c2, required=True, detail=detail2))
    allPass &= c2

    m5 = b.ma5[last]
    c3 = m5 is not None and C[last] > m5
    results.append(dict(label='③收盤站上5MA（平價不算）', pass_=c3, required=True,
                        detail=f'5MA={m5:.2f}  收盤={C[last]:.2f}' if m5 is not None else ''))
    allPass &= c3

    c4 = H[last] > H[prev]
    results.append(dict(label='④突破前一日高點（含上影線）', pass_=c4, required=True,
                        detail=f'今高={H[last]:.2f}  昨高={H[prev]:.2f}'))
    allPass &= c4

    chg = (C[last] - C[prev]) / C[prev] * 100 if C[prev] > 0 else 0
    c5 = chg >= 2.0
    results.append(dict(label='⑤漲幅2%以上', pass_=c5, required=True, detail=f'漲幅={chg:.2f}%'))
    allPass &= c5

    body = C[last] - O[last]
    maxSh = max(H[last] - C[last], O[last] - L[last])
    c6 = body > 0 and maxSh <= body
    results.append(dict(label='⑥實體紅K，影線不大於實體', pass_=c6, required=True,
                        detail=f'實體={body:.2f}  最大影線={maxSh:.2f}'))
    allPass &= c6

    vm20 = b.vm20[last]
    vr = b.volume[last] / vm20 if vm20 else 1
    c7 = vr >= 1.0
    results.append(dict(label='⑦成交量增（加分項）', pass_=c7, required=False, detail=f'量比MA20={vr:.2f}x'))

    kNow = b.kdK[last]
    kPrev = b.kdK[e - 1] if e >= 1 else None
    c8 = kNow is not None and kPrev is not None and kNow > kPrev
    results.append(dict(label='⑧指標確認（K值向上）', pass_=c8, required=True,
                        detail=(f"K={kNow:.1f}  昨K={kPrev:.1f}" if kPrev is not None else f"K={kNow:.1f}  昨K=--")
                        if kNow is not None else 'KD資料不足'))
    allPass &= c8

    reqT = sum(1 for r in results if r['required'])
    reqP = sum(1 for r in results if r['required'] and r['pass_'])
    bonus = sum(1 for r in results if not r['required'] and r['pass_'])
    return dict(results=results, allPass=bool(allPass), requiredPassed=reqP,
                requiredTotal=reqT, bonusPassed=bonus)


# ────────────────────────────────────────────────────────────────────
#  15 種進場型態
# ────────────────────────────────────────────────────────────────────
PATTERN_DEFS = [
    ('hs', '頭肩底'), ('chs', '複式頭肩底'), ('nb', 'N字底'), ('tb', '三重底'), ('rb', '圓弧底'),
    ('fb', '一字底(均線糾結)'), ('abc', '突破ABC修正下降切線'), ('channel', '突破上升軌道線'),
    ('blackk', '突破飆股大量黑K最高點'), ('kbp', 'K線橫盤的突破'),
    ('harami_bear', '母子懷抱(高檔)'), ('harami_bull', '母子懷抱(低檔)'),
    ('morning_star', '晨星'), ('evening_star', '夜星'),
]
# 夜星、母子懷抱(高檔)：原本視為看空而排除在彙總旗標外；2026-09-27 台股＋美股回測都顯示
# 強勢股出現這兩種型態多半是洗盤後續漲（美股「夜星剛形成」20日同日超額+6.6%、t=4.5），
# 改稱「高檔強勢整理」，照常計入彙總旗標。BEARISH_PATTERNS 留空保留介面，之後要排除某型態再加回來。
BEARISH_PATTERNS = set()
HIGH_CONSOLIDATION_PATTERNS = {'harami_bear', 'evening_star'}
EVENING_STAR_HIGH_POS = 0.70   # 夜星首日紅K須位於前20日收盤區間的70%以上（高檔）

_PDESC = {
    'hs': '左右肩低點相近，頭部最低，右肩不破1/2，突破頸線為買點',
    'chs': '多重肩部低點環繞單一最低頭部，最近肩部不破1/2，突破頸線為買點',
    'nb': '低點反彈後拉回不破1/2，再突破反彈高點為買點',
    'tb': '三個低點高度相近，中間兩高點形成水平頸線，突破頸線為買點',
    'rb': '價格緩跌後緩升成U型，突破起跌點高點為買點',
    'fb': '均線糾結、價格窄幅整理（區間範圍約10%內），帶量突破整理區間為買點',
    'abc': '多頭回檔呈ABC三段式下跌，A、B高點畫下降切線，C段拉回後帶量紅K突破切線為買點',
    'channel': '股價沿上升軌道緩步上漲，MA20上揚下帶量長紅收盤突破軌道上緣為買點',
    'blackk': '飆股急漲後出現大量黑K回檔，3日內帶量長紅突破其最高點為買點',
    'kbp': '三天以上(含首日)收盤未突破首日K線高低點，帶量紅K突破首日高點為買點',
    'harami_bear': '上漲高檔出現中長紅K，次日不過高不破低的黑K線為母子懷抱。回測顯示多為高檔強勢整理後續漲，不是反轉',
    'harami_bull': '下跌低檔出現中長黑K，次日不過高不破低的紅K線為母子懷抱，空頭下跌力道轉弱',
    'morning_star': '下跌出現中長黑K+變盤線+中長紅K，收盤站上首日實體中點為低檔轉折向上訊號',
    'evening_star': '高檔(前20日區間70%以上)出現中長紅K+變盤線+中長黑K。回測顯示強勢股出現此型態多為洗盤後續漲（高檔強勢整理），不是反轉',
}


def _tolerant(a, b, pct):
    base = max(abs(a), abs(b), 1e-6)
    return abs(a - b) / base <= pct


def _res(pid, name, formed=False, breakout=False, detail='尚未偵測到符合結構', line=None, line2=None, marker=None):
    return dict(id=pid, name=name, formed=formed, breakout=breakout, detail=detail,
                desc=_PDESC.get(pid, ''), line=line, line2=line2, marker=marker, justBroke=False)


def detect_patterns14(d: Bars, e):
    """14 種圖形型態（d 必須是已過濾壞K棒的序列），回傳 list[dict]"""
    O, H, L, C, V = d.open, d.high, d.low, d.close, d.volume
    last = e
    lastClose = C[last]
    vm20 = d.vm20[last]
    volConfirm = (V[last] / vm20 >= 1.3) if vm20 else False
    zz = d.zigzag(e)
    lows = [p[0] for p in zz if p[2] == 'L' and p[0] < last]
    highs = [p[0] for p in zz if p[2] == 'H' and p[0] < last]
    nlen = e + 1

    def bo_check(res):
        if res is None:
            return False, ''
        return lastClose > res, (f'頸線/壓力＝{res:.2f}　現價＝{lastClose:.2f}' + ('　(帶量突破)' if volConfirm else ''))

    def ma_up(arr, n):
        p = arr[max(0, last - n)]
        c = arr[last]
        if c is None or p is None:
            return False
        return c > p

    out = []

    # (1) 頭肩底
    r = None
    if len(lows) >= 3:
        l3 = lows[-3:]
        L1, L2, L3 = L[l3[0]], L[l3[1]], L[l3[2]]
        if _tolerant(L1, L3, 0.06) and L2 < L1 * 0.985 and L2 < L3 * 0.985:
            hb = [i for i in highs if l3[0] < i < l3[2]]
            neck = max(H[i] for i in hb) if hb else None
            if neck is not None and L3 > (L2 + neck) / 2:
                ok, det = bo_check(neck)
                r = _res('hs', '頭肩底', True, ok, det or '型態成形，等待突破頸線', line=(l3[0], neck, 0))
    out.append(r or _res('hs', '頭肩底'))

    # (2) 複式頭肩底
    r = None
    if len(lows) >= 4:
        ll = lows[-5:]
        vals = [L[i] for i in ll]
        mn = min(vals)
        hp = vals.index(mn)
        sv = [v for k, v in enumerate(vals) if k != hp]
        ok_sh = hp > 0 and hp < len(ll) - 1 and all(_tolerant(v, sv[0], 0.08) and v > mn * 1.02 for v in sv)
        if ok_sh:
            hb = [i for i in highs if ll[0] < i < ll[-1]]
            neck = max(H[i] for i in hb) if hb else None
            if neck is not None and vals[-1] > (mn + neck) / 2:
                ok, det = bo_check(neck)
                r = _res('chs', '複式頭肩底', True, ok, det or '型態成形，等待突破頸線', line=(ll[0], neck, 0))
    out.append(r or _res('chs', '複式頭肩底'))

    # (3) N字底
    r = None
    if len(lows) >= 2 and len(highs) >= 1:
        A, Cc = lows[-2], lows[-1]
        bc = [i for i in highs if A < i < Cc]
        if bc:
            B = bc[0]
            for i in bc:
                if H[i] > H[B]:
                    B = i
            half = (L[A] + H[B]) / 2
            if L[Cc] > half:
                ok, det = bo_check(H[B])
                r = _res('nb', 'N字底', True, ok, det or f'拉回未破1/2（{half:.2f}），等待突破反彈高點',
                         line=(B, H[B], 0))
    out.append(r or _res('nb', 'N字底'))

    # (4) 三重底
    r = None
    if len(lows) >= 3:
        l3 = lows[-3:]
        v = [L[i] for i in l3]
        if _tolerant(v[0], v[1], .08) and _tolerant(v[1], v[2], .08) and _tolerant(v[0], v[2], .08):
            h1 = [i for i in highs if l3[0] < i < l3[1]]
            h2 = [i for i in highs if l3[1] < i < l3[2]]
            p1 = max(H[i] for i in h1) if h1 else None
            p2 = max(H[i] for i in h2) if h2 else None
            if p1 is not None and p2 is not None and _tolerant(p1, p2, 0.05):
                res = max(p1, p2)
                ok, det = bo_check(res)
                r = _res('tb', '三重底', True, ok, det or '型態成形，等待突破壓力', line=(l3[0], res, 0))
    out.append(r or _res('tb', '三重底'))

    # (5) 圓弧底
    r = None
    ws = max(0, nlen - 40)
    wl = nlen - ws
    if wl >= 30:
        seg = wl // 3
        first = list(range(ws, ws + seg))
        mid = list(range(ws + seg, ws + wl - seg))
        tail = list(range(ws + wl - seg, ws + wl))

        def slope(idx):
            n = len(idx)
            sx = sy = sxy = sxx = 0.0
            for k, i in enumerate(idx):
                sx += k; sy += C[i]; sxy += k * C[i]; sxx += k * k
            den = (n * sxx - sx * sx) or 1
            return (n * sxy - sx * sy) / den

        def avgc(idx):
            s = 0.0
            for i in idx:
                s += C[i]
            return s / len(idx)

        midLow = min(L[i] for i in mid)
        convex = avgc(first) > midLow * 1.01 and avgc(tail) > midLow * 1.01
        shape = slope(first) < 0 and slope(tail) > 0 and convex
        ar = 0.0
        for i in range(ws, nlen):
            ar += (H[i] - L[i]) / C[i]
        ar /= wl
        if shape and ar < 0.05:
            res = max(H[i] for i in first)
            ok, det = bo_check(res)
            target = res + (res - midLow)
            r = _res('rb', '圓弧底', True, ok, (det or '弧形築底中，等待突破起跌壓力') + f'　目標價≈{target:.2f}',
                     line=(ws, res, 0))
    out.append(r or _res('rb', '圓弧底'))

    # (6) 一字底(均線糾結)
    r = None
    N = 10
    w0 = max(0, nlen - N - 1)
    win = list(range(w0, e))  # slice(-11,-1)
    if len(win) == N and all(d.ma5[i] is not None and d.ma10[i] is not None and d.ma20[i] is not None
                             and d.ma60[i] is not None for i in win):
        tangled = True
        for i in win:
            vals = [d.ma5[i], d.ma10[i], d.ma20[i], d.ma60[i]]
            if (max(vals) - min(vals)) / min(vals) > 0.05:
                tangled = False
                break
        wh = max(H[i] for i in win)
        wlw = min(L[i] for i in win)
        if tangled and (wh - wlw) / wlw <= 0.10:
            l4 = [d.ma5[last], d.ma10[last], d.ma20[last], d.ma60[last]]
            above = all(v is not None and lastClose > v for v in l4)
            bo = lastClose > wh and above and volConfirm
            t6 = wh + (wh - wlw)
            r = _res('fb', '一字底(均線糾結)', True, bo,
                     f'整理區間高點＝{wh:.2f}　現價＝{lastClose:.2f}' + ('　(帶量突破)' if volConfirm else '　(尚未帶量)')
                     + f'　目標價≈{t6:.2f}', line=(nlen - N - 1, wh, 0))
    out.append(r or _res('fb', '一字底(均線糾結)'))

    # (7) 突破ABC修正下降切線
    r = None
    rh = [i for i in highs if i >= last - 40]
    if len(rh) >= 2:
        h1, h2 = rh[-2], rh[-1]
        y1, y2 = H[h1], H[h2]
        low_between = any(h1 < li < h2 for li in lows)
        cLow = None
        for ci in range(h2 + 1, last):
            if cLow is None or L[ci] < cLow:
                cLow = L[ci]
        hasC = cLow is not None and cLow < C[h2] * 0.98
        if y2 < y1 and h2 > h1 and low_between and hasC and (h2 - h1) <= 20 and (last - h2) <= 20:
            sl = (y2 - y1) / (h2 - h1)
            line_at = y1 + sl * (last - h1)
            up20 = ma_up(d.ma20, 10)
            isRed = C[last] > O[last]
            bo = lastClose > line_at and up20 and isRed
            r = _res('abc', '突破ABC修正下降切線', True, bo,
                     f'下降切線位置≈{line_at:.2f}　C低點＝{cLow:.2f}　現價＝{lastClose:.2f}'
                     + ('　MA20上揚' if up20 else '　MA20未上揚'), line=(h1, y1, sl))
    out.append(r or _res('abc', '突破ABC修正下降切線'))

    # (8) 突破上升軌道線
    r = None
    fl = max(0, nlen - 60)
    li_ = [i for i in lows if i >= fl]
    hi_ = [i for i in highs if i >= fl]
    if len(li_) >= 2:
        l1, l2 = li_[-2], li_[-1]
        ly1, ly2 = L[l1], L[l2]
        if ly2 > ly1 and l2 > l1:
            s2 = (ly2 - ly1) / (l2 - l1)
            offs = [H[i] - (ly1 + s2 * (i - l1)) for i in hi_ if i > l1]
            offset = None
            if len(offs) >= 2:
                tol = lastClose * 0.03
                best, bc_ = None, 0
                for o in offs:
                    cnt = sum(1 for o2 in offs if abs(o - o2) <= tol)
                    if cnt > bc_ or (cnt == bc_ and (best is None or o > best)):
                        bc_, best = cnt, o
                if bc_ >= 2:
                    offset = best
            if offset is not None and offset > 0:
                upper = ly1 + s2 * (last - l1) + offset
                up20 = ma_up(d.ma20, 10)
                isRed = C[last] > O[last]
                bo = lastClose > upper and up20 and isRed and volConfirm
                r = _res('channel', '突破上升軌道線', True, bo,
                         f'軌道上緣≈{upper:.2f}　現價＝{lastClose:.2f}' + ('　帶量' if volConfirm else '　量未放大'),
                         line=(l1, ly1 + offset, s2), line2=(l1, ly1, s2))
    out.append(r or _res('channel', '突破上升軌道線'))

    # (9) 突破飆股大量黑K最高點
    r = None
    f3 = max(0, nlen - 1 - 10)
    cands = [i for i in range(f3, last) if C[i] < O[i] and d.vm20[i] and V[i] / d.vm20[i] >= 1.6]
    if cands:
        bk = cands[-1]
        if 0 <= last - bk <= 3:
            isRed = C[last] > O[last]
            up20 = ma_up(d.ma20, 10)
            bo = lastClose > H[bk] and isRed and volConfirm and up20
            r = _res('blackk', '突破飆股大量黑K最高點', True, bo,
                     f'大量黑K高點＝{H[bk]:.2f}　現價＝{lastClose:.2f}' + ('　帶量' if volConfirm else '　量未放大'),
                     line=(bk, H[bk], 0))
    out.append(r or _res('blackk', '突破飆股大量黑K最高點'))

    # (10) K線橫盤的突破
    r = None
    if nlen >= 4:
        anc = last - 3
        ok = all(not (C[j] > H[anc] or C[j] < L[anc]) for j in range(anc + 1, last))
        if ok:
            cand = anc - 1
            while cand >= 0 and (last - cand) <= 20:
                inr = all(not (C[k] > H[cand] or C[k] < L[cand]) for k in range(cand + 1, last))
                if not inr:
                    break
                anc = cand
                cand -= 1
            isRed = C[last] > O[last]
            bo = lastClose > H[anc] and isRed and volConfirm
            r = _res('kbp', 'K線橫盤的突破', True, bo,
                     f'首日K線高點＝{H[anc]:.2f}　整理天數＝{last - anc}天　現價＝{lastClose:.2f}'
                     + ('　(帶量)' if volConfirm else '　(量未放大)'), line=(anc, H[anc], 0))
    out.append(r or _res('kbp', 'K線橫盤的突破'))

    # (11) 母子懷抱(高檔)
    r = None
    if nlen >= 3:
        m, ch = last - 2, last - 1
        mb = abs(C[m] - O[m]) / C[m]
        contained = H[ch] <= H[m] and L[ch] >= L[m]
        smaller = abs(C[ch] - O[ch]) < abs(C[m] - O[m]) * 0.6
        atHigh = C[m] >= C[last - 3] if last - 3 >= 0 else True
        if C[m] > O[m] and mb >= 0.035 and contained and smaller and atHigh:
            bo = C[last] < C[ch]
            r = _res('harami_bear', '母子懷抱(高檔)', True, bo,
                     f'母K(中長紅)高點＝{H[m]:.2f}　子K收於母K範圍內　' + ('次日已確認轉折向下' if bo else '等待次日確認轉折向下'),
                     marker=(last - 1, H[m], 'up', '母子懷抱'))
    out.append(r or _res('harami_bear', '母子懷抱(高檔)'))

    # (12) 母子懷抱(低檔)
    r = None
    if nlen >= 3:
        m, ch = last - 2, last - 1
        mb = abs(C[m] - O[m]) / C[m]
        contained = H[ch] <= H[m] and L[ch] >= L[m]
        smaller = abs(C[ch] - O[ch]) < abs(C[m] - O[m]) * 0.6
        atLow = C[m] <= C[last - 3] if last - 3 >= 0 else True
        if C[m] < O[m] and mb >= 0.035 and contained and smaller and atLow:
            bo = C[last] > C[ch]
            r = _res('harami_bull', '母子懷抱(低檔)', True, bo,
                     f'母K(中長黑)低點＝{L[m]:.2f}　子K收於母K範圍內　' + ('次日已確認轉折向上' if bo else '等待次日確認轉折向上'),
                     marker=(last - 1, L[m], 'down', '母子懷抱'))
    out.append(r or _res('harami_bull', '母子懷抱(低檔)'))

    # (13) 晨星
    r = None
    if nlen >= 3:
        s1, s2, s3 = last - 2, last - 1, last
        mid1 = (O[s1] + C[s1]) / 2
        if (C[s1] < O[s1] and abs(C[s1] - O[s1]) / C[s1] >= 0.035 and abs(C[s2] - O[s2]) / C[s2] < 0.035
                and C[s3] > O[s3] and abs(C[s3] - O[s3]) / C[s3] >= 0.035 and C[s3] > mid1):
            r = _res('morning_star', '晨星', True, True,
                     f'首日黑K實體中點＝{mid1:.2f}　收盤＝{C[s3]:.2f}（已站上中點，轉折確認）',
                     marker=(last - 1, L[s2], 'down', '晨星'))
    out.append(r or _res('morning_star', '晨星'))

    # (14) 夜星（修正：限制在高檔）
    r = None
    if nlen >= 3:
        e1, e2, e3 = last - 2, last - 1, last
        mid1 = (O[e1] + C[e1]) / 2
        w = C[max(0, e1 - 19):e1 + 1]       # 含首日在內的前20日收盤
        rng = max(w) - min(w)
        pos = (C[e1] - min(w)) / rng if rng > 0 else 0
        atHigh = len(w) >= 10 and pos >= EVENING_STAR_HIGH_POS
        if (atHigh and C[e1] > O[e1] and abs(C[e1] - O[e1]) / C[e1] >= 0.035
                and abs(C[e2] - O[e2]) / C[e2] < 0.035
                and C[e3] < O[e3] and abs(C[e3] - O[e3]) / C[e3] >= 0.035 and C[e3] < mid1):
            r = _res('evening_star', '夜星', True, True,
                     f'首日紅K位於前20日區間{pos * 100:.0f}%　實體中點＝{mid1:.2f}　收盤＝{C[e3]:.2f}（已跌破中點，轉折確認）',
                     marker=(last - 1, H[e2], 'up', '夜星'))
    out.append(r or _res('evening_star', '夜星'))
    return out


def _pbup_entry(pb):
    formed = pb['allPass'] or pb['requiredPassed'] >= pb['requiredTotal'] - 1
    return dict(id='pbup', name='回後買上漲', formed=formed, breakout=pb['allPass'],
                detail=f"必要條件 {pb['requiredPassed']}/{pb['requiredTotal']} 通過" + ('　+成交量增加分' if pb['bonusPassed'] else ''),
                desc='趨勢多頭，回檔量縮價穩後，今日紅K放量突破前高為買點',
                line=None, line2=None, marker=None, justBroke=False)


class PatternCache:
    """同一檔股票逐日回測時，昨天的型態結果今天拿來判斷『剛突破』，不用重算"""

    def __init__(self, b: Bars):
        self.b = b
        self.fb, self.fmap = b.filtered()
        self.p14 = {}
        self.pbf = {}

    def p14_at(self, f):
        if f not in self.p14:
            self.p14[f] = detect_patterns14(self.fb, f)
        return self.p14[f]

    def pb_at(self, f):
        if f not in self.pbf:
            self.pbf[f] = check_pullback_buy(self.fb, f)
        return self.pbf[f]

    def detect(self, e, pb):
        """等同 JS detectPatterns(data.slice(0,e+1), pb)"""
        # 過濾後的截止位置＝e 以前（含）最後一根好K棒
        f = self.fmap[e]
        if f < 0:
            f = max([self.fmap[i] for i in range(e + 1) if self.fmap[i] >= 0] or [-1])
        if f < 0:
            return dict(results=[], anyBreakout=False, anyFormed=False, anyJustBroke=False)
        res = [dict(x) for x in self.p14_at(f)] + [_pbup_entry(pb)]
        if f >= 1:
            prev = self.p14_at(f - 1) + [_pbup_entry(self.pb_at(f - 1))]
            for r, pr in zip(res, prev):
                r['justBroke'] = bool(r['breakout'] and not pr['breakout'])
        bull = [r for r in res if r['id'] not in BEARISH_PATTERNS]
        return dict(results=res,
                    anyBreakout=any(r['breakout'] for r in bull),
                    anyFormed=any(r['formed'] for r in bull),
                    anyJustBroke=any(r['justBroke'] for r in bull))


# ────────────────────────────────────────────────────────────────────
#  布林／MACD／KDJ 綜合訊號
# ────────────────────────────────────────────────────────────────────
def core_signals(b: Bars, e):
    C = b.close
    prev = e - 1 if e >= 1 else e
    bbPos = None
    if b.bbU[e] is not None and b.bbL[e] is not None:
        w = b.bbU[e] - b.bbL[e]
        bbPos = (C[e] - b.bbL[e]) / w * 100 if w else 50
    macdState = None
    isBreakout = isPR = gcr = False
    div = False
    if b.macdHist[e] is not None and b.macdHist[prev] is not None:
        above = b.macd[e] > 0
        grow = b.macdHist[e] > b.macdHist[prev]
        if above and b.macdHist[e] > 0:
            macdState = '零軸上・紅柱增長' if grow else '零軸上・紅柱縮短'
        elif not above and b.macdHist[e] < 0:
            macdState = '零軸下・綠柱縮短' if grow else '零軸下・綠柱增長'
        else:
            macdState = '交叉轉換中'
        for i in range(max(1, e + 1 - 3), e + 1):
            if b.macd[i - 1] <= b.macdSig[i - 1] and b.macd[i] > b.macdSig[i]:
                gcr = True
                break
        widthExp = False
        if b.bbU[e] is not None and b.bbL[e] is not None:
            wn = (b.bbU[e] - b.bbL[e]) / C[e] * 100 if C[e] else 0
            ri = e - 5
            if ri >= 0 and b.bbU[ri] is not None and b.bbL[ri] is not None and C[ri]:
                widthExp = wn > (b.bbU[ri] - b.bbL[ri]) / C[ri] * 100
        isBreakout = bbPos is not None and bbPos >= 80 and widthExp and above and b.macdHist[e] > 0 and grow
        zl = [p for p in b.zigzag(e) if p[2] == 'L']
        if len(zl) >= 2:
            rl, pl = zl[-1], zl[-2]
            if rl[0] >= e - 60:
                div = rl[1] < pl[1] and b.macd[rl[0]] > b.macd[pl[0]]
        isPR = bbPos is not None and bbPos <= 20 and div and gcr
    kdjState = None
    kg = kd = False
    if b.kdjK[e] is not None and b.kdjD[e] is not None:
        kdjState = 'K>D（多方）' if b.kdjK[e] > b.kdjD[e] else ('K<D（空方）' if b.kdjK[e] < b.kdjD[e] else 'K=D')
        for i in range(max(1, e + 1 - 3), e + 1):
            a0, d0, a1, d1 = b.kdjK[i - 1], b.kdjD[i - 1], b.kdjK[i], b.kdjD[i]
            if None not in (a0, d0, a1, d1):
                if a0 <= d0 and a1 > d1:
                    kg = True
                if a0 >= d0 and a1 < d1:
                    kd = True
    return dict(bbPos=bbPos, macdState=macdState, isBreakout=isBreakout, isPullbackRebound=isPR,
                goldenCrossRecent=gcr, kdjState=kdjState, kdjGoldenCrossRecent=kg,
                kdjDeathCrossRecent=kd, divergence=div)


# ────────────────────────────────────────────────────────────────────
#  大盤（SPY）／類股ETF、相對強弱、量能
# ────────────────────────────────────────────────────────────────────
class Benchmark:
    def __init__(self, rows):
        rows = sorted(rows, key=lambda r: r['date'])
        self.date = [r['date'] for r in rows]
        self.close = [float(r['close']) for r in rows]
        n = len(rows)
        self.ma20 = [None] * n
        self.ma60 = [None] * n
        for i in range(n):
            if i >= 19:
                s = 0.0
                for j in range(i - 19, i + 1):
                    s += self.close[j]
                self.ma20[i] = s / 20
            if i >= 59:
                s = 0.0
                for j in range(i - 59, i + 1):
                    s += self.close[j]
                self.ma60[i] = s / 60
        self.idx = {d: i for i, d in enumerate(self.date)}

    def find(self, ds):
        if ds in self.idx:
            return self.idx[ds]
        import bisect
        return bisect.bisect_right(self.date, ds) - 1

    def regime(self, ds):
        i = self.find(ds)
        if i < 0:
            return None, None
        c = self.close[i]
        return (None if self.ma20[i] is None else c > self.ma20[i],
                None if self.ma60[i] is None else c > self.ma60[i])


def relative_strength(b: Bars, e, bm, lb=20):
    if bm is None or not bm.close or e + 1 <= lb:
        return None
    pc = b.close[e - lb]
    if not pc:
        return None
    sr = (b.close[e] - pc) / pc * 100
    bi = bm.find(b.date[e])
    if bi < lb:
        return None
    bp = bm.close[bi - lb]
    if not bp:
        return None
    return sr - (bm.close[bi] - bp) / bp * 100


def vol_ratio(b: Bars, e):
    v = b.vm20[e]
    return b.volume[e] / v if v else None


def vol_range_pos(b: Bars, e):
    if e + 1 < 20:
        return None
    w = b.volume[max(0, e + 1 - 252):e + 1]
    if len(w) < 20:
        return None
    t = b.volume[e]
    return sum(1 for v in w if v < t) / len(w) * 100


def vol_trend(b: Bars, e):
    if e + 1 < 10:
        return None
    a10 = sum(b.volume[e - 9:e + 1]) / 10
    a5 = sum(b.volume[e - 4:e + 1]) / 5
    if not a10:
        return None
    return (a5 - a10) / a10 * 100


# ────────────────────────────────────────────────────────────────────
#  個股分價量表（Volume Profile）── POC 版
# ────────────────────────────────────────────────────────────────────
VP_DEFAULTS = dict(lookback=120, bins=24, shadow_mult=1.0, vol_mult=1.2, body_mult=1.2, touch_tol=0.5)

VP_LABELS = {
    'vpBuySupport': '分價量表-守穩POC買進',
    'vpBuyBreakout': '分價量表-突破POC追價買進',
    'vpSellResistance': '分價量表-反彈POC遇壓賣出',
    'vpBreakdown': '分價量表-破位停損賣出',
}
VP_SIGTYPE_FIELD = {'buy_support': 'vpBuySupport', 'buy_breakout': 'vpBuyBreakout',
                    'sell_resistance': 'vpSellResistance', 'sell_breakdown': 'vpBreakdown'}


def volume_profile(b: Bars, e, lookback=120, bins=24):
    if e + 1 < 20:
        return None
    s = max(0, e + 1 - lookback)
    lo = min(b.low[s:e + 1])
    hi = max(b.high[s:e + 1])
    if not hi > lo:
        return None
    bs = (hi - lo) / bins
    vol = [0.0] * bins
    for i in range(s, e + 1):
        mid = (b.high[i] + b.low[i]) / 2
        k = min(bins - 1, max(0, int(math.floor((mid - lo) / bs))))
        vol[k] += b.volume[i]
    poc = 0
    for i in range(1, bins):
        if vol[i] > vol[poc]:
            poc = i
    tot = sum(vol)
    li = hi_i = poc
    inc = vol[poc]
    while inc < tot * 0.7 and (li > 0 or hi_i < bins - 1):
        nl = vol[li - 1] if li > 0 else -1
        nh = vol[hi_i + 1] if hi_i < bins - 1 else -1
        if nh >= nl:
            hi_i += 1
            inc += vol[hi_i]
        else:
            li -= 1
            inc += vol[li]
    return dict(pocLow=lo + poc * bs, pocHigh=lo + (poc + 1) * bs, pocPrice=lo + (poc + 0.5) * bs,
                valLow=lo + li * bs, valHigh=lo + (hi_i + 1) * bs, binSize=bs, lo=lo, hi=hi)


def vp_signal(b: Bars, e, prof, p=None):
    """以 POC 區（成交量最大價位區間）為界的4種訊號"""
    p = p or VP_DEFAULTS
    base = dict(signal=None, sigType=None, detail=None,
                pocPrice=prof['pocPrice'] if prof else None,
                pocLow=prof['pocLow'] if prof else None, pocHigh=prof['pocHigh'] if prof else None,
                vah=prof['valHigh'] if prof else None, val=prof['valLow'] if prof else None)
    if not prof or e + 1 < 22:
        return base
    O, H, L, C, V = b.open, b.high, b.low, b.close, b.volume
    pc = C[e - 1]
    isRed, isBlack = C[e] > O[e], C[e] < O[e]
    body = abs(C[e] - O[e])
    upSh = H[e] - max(O[e], C[e])
    dnSh = min(O[e], C[e]) - L[e]
    rb = range(e - 20, e)
    avgBody = sum(abs(C[i] - O[i]) for i in rb) / 20
    avgVol = sum(V[i] for i in rb) / 20
    longRed = isRed and body > avgBody * p['body_mult']
    longBlack = isBlack and body > avgBody * p['body_mult']
    hasVol = avgVol > 0 and V[e] > avgVol * p['vol_mult']
    pL, pH, pP = prof['pocLow'], prof['pocHigh'], prof['pocPrice']
    tol = prof['binSize'] * p['touch_tol']
    longLower = dnSh > 0 and dnSh >= body * p['shadow_mult']
    longUpper = upSh > 0 and upSh >= body * p['shadow_mult']

    support = pc > pH and L[e] <= pH and L[e] >= pL - tol and C[e] >= pP and longLower
    breakout = pc <= pH and C[e] > pH and longRed and hasVol
    resist = pc < pL and H[e] >= pL and H[e] <= pH + tol and C[e] <= pP and longUpper
    breakdown = pc >= pL and C[e] < pL and longBlack and hasVol

    if support:
        base.update(signal='buy', sigType='buy_support',
                    detail='守穩POC買進：股價由上方回測POC成交密集區，長下影線且收盤守住POC價（停損設POC區之下）')
    elif breakout:
        base.update(signal='buy', sigType='buy_breakout',
                    detail='突破POC追價買進：帶量長紅K由POC區突破到上方，買方消化最大套牢量')
    elif resist:
        base.update(signal='sell', sigType='sell_resistance',
                    detail='反彈POC遇壓賣出：股價由下方反彈到POC成交密集區，長上影線且收盤壓回POC價之下')
    elif breakdown:
        base.update(signal='sell', sigType='sell_breakdown',
                    detail='破位停損賣出：帶量長黑K跌破POC區，賣方潰散，進入成交量真空區（停損/減碼）')
    return base


# ────────────────────────────────────────────────────────────────────
#  旗標列（批次即時／回測共用）
# ────────────────────────────────────────────────────────────────────
PH_FIELDS = ['ph_' + pid for pid, _ in PATTERN_DEFS] + ['ph_pbup']



# ── 新增技術面欄位（2026-09-30）：52週高點、均線多頭排列、布林收窄、向上跳空 ──
LONG_HISTORY_DAYS = 400   # 52週高點需要約250根K棒；批次分析會多抓到400天只用來算這幾個欄位


def tech_extras(b, e):
    """52週高點距離／創新高、均線多頭排列、布林寬度在近半年的百分位、近3日向上跳空、
    3日內突破季線／半年線、連續放量、MACD零軸下金叉。資料不足時為 None"""
    out = dict(high52Dist=None, newHigh52=None, maBull=None, bbwRank=None, gapUp3=None,
               crossMa60_3=None, crossMa100_3=None, vol3Ratio=None, gcBelow0_3=None,
               udVolRatio20=None, cmf20=None, obvNewHigh60=None,
               bias20=None, pullMa60=None, limitUp3=None, drop5=None, nr7=None)
    if e < 0 or e >= b.n:
        return out
    if e >= 249:
        mx = max(b.high[e - 249:e + 1])
        prev = max(b.high[e - 249:e])
        out['high52Dist'] = (b.close[e] / mx - 1) * 100 if mx > 0 else None
        out['newHigh52'] = int(b.high[e] > prev)
    m5, m20, m60 = b.ma5[e], b.ma20[e], b.ma60[e]
    if None not in (m5, m20, m60):
        out['maBull'] = int(m5 > m20 > m60 and b.close[e] > m20)

    def bw(i):
        u, l = b.bbU[i], b.bbL[i]
        if u is None or l is None or (u + l) <= 0:
            return None
        return (u - l) / ((u + l) / 2)
    cur = bw(e)
    if cur is not None and e >= 119:
        ws = [w for w in (bw(i) for i in range(e - 119, e + 1)) if w is not None]
        if len(ws) >= 100:
            out['bbwRank'] = sum(1 for w in ws if w <= cur) / len(ws) * 100
    if e >= 3:
        out['gapUp3'] = int(any(b.low[e - k] > b.high[e - k - 1] for k in range(3)))
    # 3日內收盤由下往上突破季線(MA60)／半年線(MA100)，且今天仍站在線上（2026-10-03 參考 BBW+MACD 掃描器新增）
    if b._ma100 is None:
        b._ma100 = b._ma(b.close, 100)
    for fld, ma in (('crossMa60_3', b.ma60), ('crossMa100_3', b._ma100)):
        if e >= 3 and None not in (ma[e - 3], ma[e]):
            out[fld] = int(b.close[e] >= ma[e] and any(
                b.close[j - 1] < ma[j - 1] and b.close[j] >= ma[j] for j in range(e - 2, e + 1)))
    # 連續放量：近3日均量 ÷ 再往前20日均量
    if e >= 22:
        base = sum(b.volume[e - 22:e - 2]) / 20
        out['vol3Ratio'] = (sum(b.volume[e - 2:e + 1]) / 3) / base if base > 0 else None
    # MACD 零軸下（DIF<0）3日內黃金交叉＝低檔轉折
    if e >= 3:
        out['gcBelow0_3'] = int(any(b.macd[j - 1] <= b.macdSig[j - 1] and b.macd[j] > b.macdSig[j] and b.macd[j] < 0
                                    for j in range(e - 2, e + 1)))
    # 2026-10-04 買賣力道近似（日線沒有內外盤，用收盤在當日區間的位置／漲跌日量推估）
    out.update(dict(udVolRatio20=None, cmf20=None, obvNewHigh60=None))
    if e >= 20:
        up = dn = 0.0
        mfv = vs = 0.0
        for j in range(e - 19, e + 1):
            v = b.volume[j]
            if b.close[j] > b.close[j - 1]:
                up += v
            elif b.close[j] < b.close[j - 1]:
                dn += v
            rng = b.high[j] - b.low[j]
            if rng > 0:
                mfv += ((b.close[j] - b.low[j]) - (b.high[j] - b.close[j])) / rng * v
            vs += v
        out['udVolRatio20'] = min(up / dn, 99.0) if dn > 0 else (99.0 if up > 0 else None)
        out['cmf20'] = mfv / vs if vs > 0 else None
    if e >= 61:
        # OBV 從 e-60 起算（起點＝0），今天的 OBV 高於前60天每一天＝OBV創60日新高
        obv, mx = 0.0, 0.0
        for j in range(e - 59, e):
            obv += b.volume[j] if b.close[j] > b.close[j - 1] else (-b.volume[j] if b.close[j] < b.close[j - 1] else 0.0)
            mx = max(mx, obv)
        obv += b.volume[e] if b.close[e] > b.close[e - 1] else (-b.volume[e] if b.close[e] < b.close[e - 1] else 0.0)
        out['obvNewHigh60'] = int(obv > mx)
    # 2026-10-05 新增：短線乖離、多頭回測季線、近3日漲停（台股）、近5日跌幅與NR7窄幅日（美股）
    out.update(dict(bias20=None, pullMa60=None, limitUp3=None, drop5=None, nr7=None))
    if b.ma20[e]:
        out['bias20'] = (b.close[e] / b.ma20[e] - 1) * 100
    if e >= 10 and b.ma60[e] and b.ma60[e - 10]:
        out['pullMa60'] = int(b.ma60[e] > b.ma60[e - 10] and abs(b.close[e] / b.ma60[e] - 1) <= 0.03)
    if e >= 3:
        out['limitUp3'] = int(any(b.close[j - 1] > 0 and b.close[j] / b.close[j - 1] - 1 >= 0.095 for j in range(e - 2, e + 1)))
    if e >= 5 and b.close[e - 5]:
        out['drop5'] = (b.close[e] / b.close[e - 5] - 1) * 100
    if e >= 6:
        rg = [b.high[j] - b.low[j] for j in range(e - 6, e + 1)]
        out['nr7'] = int(rg[-1] < min(rg[:-1]))
    return out


def trim_rows(rows, days):
    """只保留最近 days 天（和直接抓 days 天的結果相同）"""
    cut = (dt.date.today() - dt.timedelta(days=days)).isoformat()
    return [r for r in rows if r['date'] >= cut]


def build_flag_row(b: Bars, e, bm, pc: PatternCache, vp_params=None, extras=None):
    """回傳 (row, info)：row 是回測／條件旗標用的欄位，info 是批次表格顯示用的明細"""
    vpp = vp_params or VP_DEFAULTS
    dm = score_dmi(b, e)
    sig = core_signals(b, e)
    rs = relative_strength(b, e, bm, 20)
    vr = vol_ratio(b, e)
    vrp = vol_range_pos(b, e)
    vt = vol_trend(b, e)
    prof = volume_profile(b, e, vpp['lookback'], vpp['bins'])
    vps = vp_signal(b, e, prof, vpp)
    a20, a60 = bm.regime(b.date[e]) if bm else (None, None)
    pb = check_pullback_buy(b, e)
    pt = pc.detect(e, pb)
    row = dict(
        evalDate=b.date[e], score=dm['score'], plusDI=dm['plusDI'], minusDI=dm['minusDI'],
        adx=dm['adx'], adxr=dm['adxr'], bbPos=sig['bbPos'],
        isBreakout=int(sig['isBreakout']), isPullbackRebound=int(sig['isPullbackRebound']),
        goldenCrossRecent=int(sig['goldenCrossRecent']),
        kdjGoldenCrossRecent=int(sig['kdjGoldenCrossRecent']), kdjDeathCrossRecent=int(sig['kdjDeathCrossRecent']),
        relStrength20=rs, volRatio=vr, volRangePos=vrp, volTrend=vt,
        vpPocPrice=vps['pocPrice'],
        benchmarkAbove20=None if a20 is None else int(a20), benchmarkAbove60=None if a60 is None else int(a60),
        patternFormed=int(pt['anyFormed']), patternBreakout=int(pt['anyBreakout']),
        patternJustBroke=int(pt['anyJustBroke']), pbAllPass=int(pb['allPass']),
    )
    for f in VP_LABELS:
        row[f] = 0
    if vps['sigType']:
        row[VP_SIGTYPE_FIELD[vps['sigType']]] = 1
    for r in pt['results']:
        row['ph_' + r['id']] = int(r['justBroke'])
    ex = extras or {}
    row['divTotal'] = ex.get('divTotal')
    row['priceYoy1q'] = ex.get('priceYoy1q')
    sb = ex.get('sector_bm')
    s20, s60 = sb.regime(b.date[e]) if sb else (None, None)
    row['sectorAbove20'] = None if s20 is None else int(s20)
    row['sectorAbove60'] = None if s60 is None else int(s60)
    row['confluenceCount'] = confluence_count(row)
    tx = (extras or {}).get('tech')
    if tx:
        row.update(tx)
    else:   # 回測：當下這根K棒算（中期動能需要大盤）
        row.update(tech_extras(b, e))
        row.update(mid_momentum(b, e, bm))
        row.update(risk_feats(b, e, bm))
    row['secMom'] = sector_mom(sb, bm, b.date[e])
    for k in ('epsSurprise', 'earnDays', 'earnGap20', 'earnNext') + PT_KEYS + EV_KEYS + FQ_KEYS + MKT_DD_KEYS:
        if k in ex:
            row[k] = ex[k]
    info = dict(dm=dm, sig=sig, pb=pb, pt=pt, prof=prof, vps=vps, rs=rs, vr=vr)
    return row, info


def confluence_count(r):
    c = 0
    if r.get('patternJustBroke') == 1:
        c += 1
    if r.get('kdjGoldenCrossRecent') == 1 or r.get('kdjDeathCrossRecent') == 1:
        c += 1
    if r.get('goldenCrossRecent') == 1:
        c += 1
    bp = r.get('bbPos')
    if isnum(bp) and (bp <= 20 or bp >= 80):
        c += 1
    vr = r.get('volRatio')
    if isnum(vr) and vr >= 1.5:
        c += 1
    return c


# ────────────────────────────────────────────────────────────────────
#  條件旗標定義（多因子複選搜尋／飆股搜尋／指定組合共用）
# ────────────────────────────────────────────────────────────────────
def _col(df, c):
    return df[c] if c in df.columns else pd.Series(np.nan, index=df.index)


# 美股：2026-09-27 回測中分價量表四個訊號單獨看都沒有超額報酬，不當組合搜尋條件；要恢復改成 True
USE_VP_FLAGS_US = False


# 新增的技術面條件旗標（欄位, 名稱, 判斷式）
NEW_TECH_FLAGS = [
    ('newHigh52', '創52週新高', lambda s: s.eq(1)),
    ('high52Dist', '距52週高點≤5%', lambda s: s.ge(-5)),
    ('maBull', '均線多頭排列(5>20>60且站上月線)', lambda s: s.eq(1)),
    ('bbwRank', '布林通道收窄(寬度近半年最低20%)', lambda s: s.le(20)),
    ('gapUp3', '近3日向上跳空缺口', lambda s: s.eq(1)),
    # 2026-10-03 參考 BBW+MACD 掃描器新增；2026-10-04 三年三段回測：突破季線／半年線、MACD零軸下金叉無效或反向，
    # 已移除旗標（crossMa60_3／crossMa100_3／gcBelow0_3 欄位仍保留在回測紀錄裡）
    ('vol3Ratio', '連續放量(近3日均量≥1.5倍前20日均量)', lambda s: s.ge(1.5)),
    # 2026-10-04 買賣力道近似（待回測驗證）
    ('udVolRatio20', '漲時量≥跌時量1.5倍(近20日)', lambda s: s.ge(1.5)),
    ('cmf20', 'CMF資金流買方佔優(近20日≥0.1)', lambda s: s.ge(0.1)),
    ('obvNewHigh60', 'OBV能量潮創60日新高', lambda s: s.eq(1)),
    # 2026-10-05 新增（待回測驗證）
    ('pullMa60', '多頭回測季線(季線上揚、距季線±3%)', lambda s: s.eq(1)),
    ('bias20', '短線過熱(高於月線≥20%)', lambda s: s.ge(20)),
    ('drop5', '近5日跌幅≥8%(短線超跌)', lambda s: s.le(-8)),
    ('nr7', 'NR7窄幅日(近7日振幅最小)', lambda s: s.eq(1)),
]
# 不放進「多因子複選搜尋／飆股搜尋」的條件（回測貢獻極低或與個別型態重複；指定組合比對與統計仍可使用）
SEARCH_EXCLUDE_FLAGS = {'型態成形中', '型態突破確認', '型態剛形成(剛突破)', '突破上升軌道線剛形成',
                        '分價量表-守穩POC買進', '分價量表-突破POC追價買進', '分價量表-反彈POC遇壓賣出', '分價量表-破位停損賣出'}
# 2026-10-05 美股三年三段回測稽核：下列條件單獨無效（或只在單一行情有效），且幾乎不出現在三段都穩定的選股／飆股組合，
# 不再放進搜尋以減少雜訊與運算量（指定組合比對、追蹤統計、單一條件表仍保留）
SEARCH_EXCLUDE_FLAGS |= {'跌深反彈盤', '頭肩底剛形成', '複式頭肩底剛形成', '一字底(均線糾結)剛形成', '三重底剛形成', '圓弧底剛形成', '地量(≤0.5倍均量)', '量能區間低檔(≤10百分位)', '突破飆股大量黑K最高點剛形成', 'K線橫盤的突破剛形成', '突破ABC修正下降切線剛形成', 'N字底剛形成'}
# 2026-10-05 三年六段回測：多頭回測季線、中期弱勢 三年都明顯負報酬，不再放進搜尋（單一條件表仍顯示，可當警示）
SEARCH_EXCLUDE_FLAGS |= {'多頭回測季線(季線上揚、距季線±3%)', '中期弱勢(12-1月輸大盤≥20%)'}


def search_flags(df):
    return {k: v for k, v in build_condition_flags(df).items() if k not in SEARCH_EXCLUDE_FLAGS}


def _period_masks(dates):
    """資料跨度 ≥18個月切三段（配合「三年分三次回測」合併後逐段驗證），否則切前後兩半；同一天不會被切開。
    回傳 ([(段名, 布林遮罩), ...], 說明文字)"""
    ud = np.unique(dates)
    if len(ud) < 4:
        return [], ''
    span = (dt.date.fromisoformat(str(ud[-1])[:10]) - dt.date.fromisoformat(str(ud[0])[:10])).days
    k = 3 if span >= 540 and len(ud) >= 6 else 2
    cuts = [ud[len(ud) * i // k] for i in range(1, k)]
    # 三段的命名和「三年分三段」回測一致：第1段＝最近1年、第3段＝最早（欄位由舊到新排列）
    labels = ['前半', '後半'] if k == 2 else ['第3段(最早)', '第2段', '第1段(最近)']
    parts = []
    for i in range(k):
        m = np.ones(len(dates), bool)
        if i > 0:
            m &= dates >= cuts[i - 1]
        if i < k - 1:
            m &= dates < cuts[i]
        parts.append((labels[i], m))
    desc = (f'前後半段以 {cuts[0]} 為界' if k == 2 else f'依評估日分三段（以 {cuts[0]}、{cuts[1]} 為界）')
    return parts, desc


def _t_of(ex):
    n = len(ex)
    if n < 5:
        return None
    sd = ex.std(ddof=1)
    return round(float(ex.mean() / (sd / math.sqrt(n))), 2) if sd > 0 else None


def build_condition_flags(df: pd.DataFrame):
    """回傳 {旗標名稱: bool Series}；欄位全部是空值的旗標不會出現（跟 HTML 版規則一致）"""
    F = {}

    def has(c):
        return c in df.columns and df[c].notna().any()

    def eq1(c):
        return _col(df, c).eq(1)

    sc = _col(df, 'score')
    F['多方力道≥65'] = sc.ge(65)
    F['多方力道≥80'] = sc.ge(80)
    F['強勢突破盤'] = eq1('isBreakout')
    F['跌深反彈盤'] = eq1('isPullbackRebound')
    bp = _col(df, 'bbPos')
    F['布林通道低檔(≤20%)'] = bp.le(20)
    F['布林通道高檔(≥80%)'] = bp.ge(80)
    F['MACD近3日內黃金交叉'] = eq1('goldenCrossRecent')
    if has('kdjGoldenCrossRecent'):
        F['KDJ近3日內黃金交叉'] = eq1('kdjGoldenCrossRecent')
    if has('kdjDeathCrossRecent'):
        F['KDJ近3日內死亡交叉'] = eq1('kdjDeathCrossRecent')
    if has('relStrength20'):
        F['相對強弱為正(強於大盤)'] = df['relStrength20'].gt(0)
        F['相對強弱為負(弱於大盤)'] = df['relStrength20'].lt(0)
        F['近20日強於大盤≥10%'] = df['relStrength20'].ge(10)
    if has('volRatio'):
        F['爆量(≥1.5倍均量)'] = df['volRatio'].ge(1.5)
        F['爆量(≥2倍均量)'] = df['volRatio'].ge(2)
        F['地量(≤0.5倍均量)'] = df['volRatio'].le(0.5)
    if has('volRangePos'):
        F['量能區間高檔(≥90百分位)'] = df['volRangePos'].ge(90)
        F['量能區間低檔(≤10百分位)'] = df['volRangePos'].le(10)
    if has('volTrend'):
        F['量能斜率轉強(近5日均量>近10日均量20%以上)'] = df['volTrend'].ge(20)
        F['量能斜率轉弱(近5日均量<近10日均量20%以上)'] = df['volTrend'].le(-20)
    if USE_VP_FLAGS_US and has('vpBuySupport'):
        for fld, lbl in VP_LABELS.items():
            F[lbl] = eq1(fld)
    if has('benchmarkAbove20'):
        F['大盤站上20日均線'] = eq1('benchmarkAbove20')
        F['大盤跌破20日均線'] = _col(df, 'benchmarkAbove20').eq(0)
    if has('benchmarkAbove60'):
        F['大盤站上60日均線'] = eq1('benchmarkAbove60')
        F['大盤跌破60日均線'] = _col(df, 'benchmarkAbove60').eq(0)
    if has('sectorAbove20'):
        F['類股站上20日均線'] = eq1('sectorAbove20')
        F['類股跌破20日均線'] = _col(df, 'sectorAbove20').eq(0)
    if has('sectorAbove60'):
        F['類股站上60日均線'] = eq1('sectorAbove60')
        F['類股跌破60日均線'] = _col(df, 'sectorAbove60').eq(0)
    if has('patternFormed'):
        F['型態成形中'] = eq1('patternFormed')
    if has('patternBreakout'):
        F['型態突破確認'] = eq1('patternBreakout')
    if has('patternJustBroke'):
        F['型態剛形成(剛突破)'] = eq1('patternJustBroke')
    if has('pbAllPass'):
        F['回後買上漲全通過'] = eq1('pbAllPass')
    # 2026-10-04 美股新增：財報驚喜／財報後跳空（PEAD）、中期動能（扣近1月）
    if has('epsSurprise') and has('earnDays'):
        es, ed = df['epsSurprise'], df['earnDays']
        recent = ed.le(63)
        F['近1季財報EPS優於預期'] = es.gt(0) & recent
        F['近1季財報EPS大幅優於預期(≥10%)'] = es.ge(10) & recent
        F['近1季財報EPS低於預期'] = es.lt(0) & recent
    if has('earnGap20'):
        F['近20日財報跳空上漲'] = eq1('earnGap20')
    # 2026-10-20 新增：營收驚喜、股數變化、評等升降、內部人買進、VIX（待回測驗證）
    if has('revSurprise') and has('earnDays'):
        rsp, red = df['revSurprise'], df['earnDays'].le(63)
        F['近1季營收優於預期'] = rsp.gt(0) & red
        F['近1季營收低於預期'] = rsp.lt(0) & red
        if has('epsSurprise'):
            F['近1季EPS與營收雙優於預期'] = df['epsSurprise'].gt(0) & rsp.gt(0) & red
    # 2026-11-02 新增：財報品質＋P/E 位階（待回測驗證）
    if has('pePct'):
        F['P/E近3年低檔(≤20%)'] = df['pePct'].le(20)
        F['P/E近3年高檔(≥80%)'] = df['pePct'].ge(80)
    if has('pe'):
        F['P/E<15倍'] = df['pe'].gt(0) & df['pe'].lt(15)
        F['P/E≥40倍'] = df['pe'].ge(40)
    if has('peLoss'):
        F['近四季虧損(EPS合計≤0)'] = df['peLoss'].eq(1)
    if has('roe'):
        F['ROE≥20%(近四季)'] = df['roe'].ge(20)
        F['ROE<5%(近四季)'] = df['roe'].lt(5)
    if has('gmYoY'):
        F['毛利率年增≥2pp(最新季)'] = df['gmYoY'].ge(2)
        F['毛利率年減≥2pp(最新季)'] = df['gmYoY'].le(-2)
    if has('gmUp2'):
        F['毛利率連2季年增'] = df['gmUp2'].eq(1)
    if has('fcfYld'):
        F['自由現金流殖利率≥5%'] = df['fcfYld'].ge(5)
        F['自由現金流為負(近四季)'] = df['fcfYld'].lt(0)
    if has('accr'):
        F['應計比率高(盈餘品質差，≥5%)'] = df['accr'].ge(5)
        F['應計比率低(現金流>盈餘，≤-5%)'] = df['accr'].le(-5)
    if has('shsChg1y'):
        F['流通股數近一年減少≥2%(庫藏股)'] = df['shsChg1y'].le(-2)
        F['流通股數近一年增加≥5%(稀釋)'] = df['shsChg1y'].ge(5)
    if has('gUp30'):
        F['近30日升評(升評>降評)'] = df['gUp30'].gt(_col(df, 'gDn30').fillna(0))
        F['近30日降評(降評>升評)'] = _col(df, 'gDn30').gt(df['gUp30'].fillna(0))
    if has('insBuyN90'):
        F['近90日內部人買進'] = df['insBuyN90'].ge(1)
        F['近90日≥2位內部人買進'] = df['insBuyN90'].ge(2)
    if has('vix'):
        F['VIX≥30(恐慌)'] = df['vix'].ge(30)
        F['VIX≥25(偏高)'] = df['vix'].ge(25)
        F['VIX<15(過度樂觀)'] = df['vix'].lt(15)
    # 2026-10-22 新增：純價格的風險／時機因子（待回測驗證）
    if has('max1d20'):
        F['近20日單日最大漲幅≥10%(樂透股)'] = df['max1d20'].ge(10)
        # 2026-10-30 全美股三份樣本交叉驗證：近20日平淡（最大單日漲幅<3%）、低特有波動三年都跑輸 → 當避開警示
        F['近20日最大單日漲幅<3%(平淡)'] = df['max1d20'].lt(3)
    if has('ivol60'):
        F['低特有波動(年化≤20%)'] = df['ivol60'].le(20)
        F['高特有波動(年化≥60%)'] = df['ivol60'].ge(60)
    if has('beta60'):
        F['低Beta(<0.8)'] = df['beta60'].lt(0.8)
        F['高Beta(>1.5)'] = df['beta60'].gt(1.5)
    if has('ret20'):
        F['近20日跌幅≥10%(一個月反轉)'] = df['ret20'].le(-10)
    if has('earnNext'):
        F['距下次財報≤10個交易日'] = df['earnNext'].ge(1) & df['earnNext'].le(10)
    if has('secMom'):
        F['所屬類股近6個月強於大盤'] = df['secMom'].gt(0)
        F['所屬類股近6個月弱於大盤'] = df['secMom'].lt(0)
    # 2026-10-20 新增：分析師目標價（待回測驗證）
    if has('ptUpside'):
        F['目標價上檔空間≥20%'] = df['ptUpside'].ge(20)
        F['目標價上檔空間≥40%'] = df['ptUpside'].ge(40)
        F['股價高於目標價'] = df['ptUpside'].lt(0)
    if has('ptRevNet30'):
        F['近30日目標價上調(調高>調低)'] = df['ptRevNet30'].gt(0)
        F['近30日目標價下調(調低>調高)'] = df['ptRevNet30'].lt(0)
    if has('rs12_1'):
        F['中期強勢(12-1月勝大盤≥20%)'] = df['rs12_1'].ge(20)
        F['中期弱勢(12-1月輸大盤≥20%)'] = df['rs12_1'].le(-20)
    if has('rs6_1'):
        F['半年強勢(6-1月勝大盤≥10%)'] = df['rs6_1'].ge(10)
    for fld, lbl, fn in NEW_TECH_FLAGS:
        if has(fld):
            F[lbl] = fn(df[fld])
    if has('divTotal'):
        F['近1季乖離度為正(營收優於股價)'] = df['divTotal'].gt(0)
        F['近1季乖離度為負(股價超前營收)'] = df['divTotal'].lt(0)
    if has('priceYoy1q'):
        F['近1季均價YoY為正'] = df['priceYoy1q'].gt(0)
        F['近1季均價YoY為負'] = df['priceYoy1q'].lt(0)
    if any(has(f) for f in PH_FIELDS):
        for pid, name in PATTERN_DEFS:
            F[name + '剛形成'] = eq1('ph_' + pid)
    return {k: v.fillna(False).astype(bool) for k, v in F.items()}


# ────────────────────────────────────────────────────────────────────
#  回測統計
# ────────────────────────────────────────────────────────────────────
HORIZONS = [5, 10, 20]


def stat_row(label_key, label_val, g: pd.DataFrame):
    row = {label_key: label_val, '樣本數': len(g)}
    for h in HORIZONS:
        v = g[f'ret{h}d'].dropna()
        row[f'{h}日平均報酬%'] = round(v.mean(), 2) if len(v) else None
        row[f'{h}日勝率%'] = round((v > 0).mean() * 100, 1) if len(v) else None
        row[f'{h}日中位數%'] = round(v.median(), 2) if len(v) else None
    return row


def score_buckets(df):
    def bk(s):
        return '80-100（積極做多）' if s >= 80 else '65-79（可考慮進場）' if s >= 65 else '50-64（觀望）' if s >= 50 else '0-49（不建議）'
    order = ['0-49（不建議）', '50-64（觀望）', '65-79（可考慮進場）', '80-100（積極做多）']
    b = df['score'].map(bk)
    return pd.DataFrame([stat_row('評分區間', k, df[b == k]) for k in order if (b == k).any()])


def tag_hitrate(df, field, label):
    if field not in df.columns or df[field].isna().all():
        return pd.DataFrame()
    rows = []
    for val, nm in ((0, '否'), (1, '是')):
        g = df[df[field] == val]
        if len(g):
            rows.append(stat_row('標記', f'{label}＝{nm}', g))
    return pd.DataFrame(rows)


def baseline_row(df):
    return pd.DataFrame([stat_row('標記', '全體基準', df)])


def new_tech_table(df):
    rows = []
    flg = build_condition_flags(df)
    for fld, lbl, _ in NEW_TECH_FLAGS:
        if lbl not in flg or fld not in df.columns:
            continue
        ok = df[fld].notna().values
        yes = flg[lbl].values & ok
        for nm, m in (('是', yes), ('否', ok & ~yes)):
            if m.sum():
                rows.append(stat_row('條件', f'{lbl}＝{nm}', df[m]))
    return pd.DataFrame(rows)


def pattern_hits(df):
    rows = []
    for pid, name in PATTERN_DEFS:
        c = 'ph_' + pid
        if c not in df.columns:
            continue
        g = df[df[c] == 1]
        if len(g) >= 10:
            rows.append(stat_row('型態', name + '剛形成', g))
    rows.sort(key=lambda r: -r['樣本數'])
    return pd.DataFrame(rows)


def confluence_table(df):
    rows = []
    for n in range(6):
        g = df[df['confluenceCount'] == n]
        if len(g):
            rows.append(stat_row('訊號堆疊數量', f'{n}個訊號同時觸發', g))
    return pd.DataFrame(rows)


def grid_search(df, h):
    col = f'ret{h}d'
    v = df.dropna(subset=[col, 'plusDI', 'minusDI', 'adx'])
    if not len(v):
        return pd.DataFrame()
    pdi, mdi, adx = v['plusDI'].values, v['minusDI'].values, v['adx'].values
    adxr = v['adxr'].values
    ret = v[col].values
    out = []
    for cap in (30, 40, 50):
        for bonus in (15, 20, 25):
            for w in (0.4, 0.5, 0.6):
                amax = max(0, 100 - 100 * w - bonus)
                s = pdi + mdi
                dom = np.where(s > 0, pdi / np.where(s > 0, s, 1) * 100, 50)
                sc = dom * w + np.minimum(adx, cap) / cap * amax + np.where(~np.isnan(adxr) & (adx > adxr), bonus, 0)
                sc = np.clip(sc, 0, 100)
                for thr in (50, 65, 80):
                    m = sc >= thr
                    if m.sum() < 20:
                        continue
                    r = ret[m]
                    out.append({'方向性權重': w, 'ADX滿分上限': cap, 'ADXR加分': bonus, '買進門檻': thr,
                                '訊號數': int(m.sum()), f'{h}日平均報酬%': round(r.mean(), 2),
                                f'{h}日勝率%': round((r > 0).mean() * 100, 1)})
    out.sort(key=lambda r: -r[f'{h}日平均報酬%'])
    return pd.DataFrame(out[:15])


def _flag_matrix(df, flags):
    names = list(flags.keys())
    M = np.column_stack([flags[n].values for n in names]) if names else np.zeros((len(df), 0), bool)
    return names, M


def combo_search(df, h, max_size=3, min_samples=50, min_winrate=50.0, skip_redundant=True, sort_by='t'):
    """多因子複選搜尋：窮舉1~3個條件的AND組合；向量化，50個旗標約數秒完成"""
    col = f'ret{h}d'
    valid = df[col].notna().values
    v = df[valid].reset_index(drop=True)
    flags = {kk: pd.Series(ff.values[valid]) for kk, ff in search_flags(df).items()}
    names, M = _flag_matrix(v, flags)
    k = len(names)
    if not len(v) or not k:
        return pd.DataFrame(), 0, {}
    ret = v[col].values.astype(float)
    pos = ret > 0
    base = dict(n=len(v), avg=ret.mean(), win=pos.mean() * 100, median=float(np.median(ret)))
    # 同日超額報酬：扣掉同一評估日全部紀錄的平均報酬（去除大盤齊漲齊跌的共同成分）
    if 'evalDate' in v.columns:
        exr = ret - v.groupby('evalDate')[col].transform('mean').values.astype(float)
    else:
        exr = ret - ret.mean()
    Mi = M.astype(np.int32)
    single = Mi.sum(0)
    pair = Mi.T @ Mi
    tested = 0
    hitsz = {1: [], 2: [], 3: []}   # (combo tuple, n, sum, winrate)，依條件數分開保持窮舉順序

    def consider(combo, n, s, w):
        if n < min_samples:
            return
        wr = w / n * 100
        if wr < min_winrate:
            return
        hitsz[len(combo)].append((combo, n, s, wr))

    # size 1
    for i in range(k):
        tested += 1
        n = single[i]
        if n:
            m = M[:, i]
            consider((i,), int(n), ret[m].sum(), int(pos[m].sum()))
    if max_size >= 2:
        for i in range(k):
            idx_i = np.flatnonzero(M[:, i])
            if not len(idx_i):
                tested += k - i - 1
                continue
            sub = M[idx_i]
            rs = ret[idx_i]
            ps = pos[idx_i].astype(np.int64)
            cnt = sub.sum(0)
            sm = rs @ sub
            wn = ps @ sub
            for j in range(i + 1, k):
                tested += 1
                n = int(cnt[j])
                if skip_redundant and (n == single[i] or n == single[j]):
                    continue
                consider((i, j), n, sm[j], int(wn[j]))
            if max_size >= 3:
                for j in range(i + 1, k):
                    nij = int(cnt[j])
                    if nij < min_samples:
                        tested += k - j - 1
                        continue
                    sel = sub[:, j]
                    sub2 = sub[sel]
                    rs2 = rs[sel]
                    ps2 = ps[sel]
                    c2 = sub2.sum(0)
                    s2 = rs2 @ sub2
                    w2 = ps2 @ sub2
                    for l in range(j + 1, k):
                        tested += 1
                        n = int(c2[l])
                        if skip_redundant and (n == nij or n == pair[i, l] or n == pair[j, l]):
                            continue
                        consider((i, j, l), n, s2[l], int(w2[l]))
    rows = []
    # 前後半段驗證：依評估日切兩半，各自算同日調整 t 值；兩段都 ≥2 才比較像真訊號、不是某段行情的巧合
    parts, pdesc = _period_masks(v['evalDate'].astype(str).values) if 'evalDate' in v.columns else ([], '')
    base['parts'] = pdesc
    for combo, n, s, wr in hitsz[1] + hitsz[2] + hitsz[3]:
        m = np.all(M[:, list(combo)], axis=1)
        r = ret[m]
        avg = r.mean()
        ex = exr[m]
        exm = ex.mean()
        sd = ex.std(ddof=1) if n > 1 else float('nan')
        t = exm / (sd / math.sqrt(n)) if sd and sd > 0 else float('nan')
        rows.append({'條件組合': ' ＋ '.join(names[i] for i in combo), '條件數': len(combo), '樣本數': n,
                     f'{h}日平均報酬%': round(avg, 2), f'{h}日勝率%': round(wr, 1),
                     '同日超額報酬%': round(exm, 2), '中位數報酬%': round(float(np.median(r)), 2),
                     't值(同日調整)': round(t, 2) if not math.isnan(t) else None})
        if parts:
            ts = [_t_of(exr[m & pm]) for _, pm in parts]
            ok = [x is not None and x >= 2 for x in ts]
            for (lbl, _), t_ in zip(parts, ts):
                rows[-1][f't值({lbl})'] = t_
            rows[-1]['各段一致'] = '✅' if all(ok) else (f'⚠️{sum(ok)}/{len(ok)}' if any(ok) else '')
    out = pd.DataFrame(rows)
    if len(out):
        if sort_by == 't':   # 依同日調整t值排序：優先列出「真的比同一天其他股票強」的選股型組合
            out = out.sort_values('t值(同日調整)', ascending=False, kind='mergesort', na_position='last').reset_index(drop=True)
        else:
            out = out.sort_values(f'{h}日勝率%', ascending=False, kind='mergesort').reset_index(drop=True)
    return out, tested, base


def moonshot_search(df, h, threshold=30.0, max_size=3, min_samples=20, min_pct=10.0, skip_redundant=True):
    col = f'ret{h}d'
    valid = df[col].notna().values
    v = df[valid].reset_index(drop=True)
    flags = {kk: pd.Series(ff.values[valid]) for kk, ff in search_flags(df).items()}
    names, M = _flag_matrix(v, flags)
    k = len(names)
    if not len(v) or not k:
        return pd.DataFrame(), 0, {}
    ret = v[col].values.astype(float)
    moon = ret > threshold
    base = dict(n=len(v), moonN=int(moon.sum()), pct=moon.mean() * 100,
                avg=ret[moon].mean() if moon.any() else float('nan'))
    Mi = M.astype(np.int32)
    single = Mi.sum(0)
    pair = Mi.T @ Mi
    tested = 0
    hitsz = {1: [], 2: [], 3: []}

    def consider(combo, n, mn):
        if n < min_samples or mn == 0:
            return
        if mn / n * 100 < min_pct:
            return
        hitsz[len(combo)].append((combo, n, mn))

    for i in range(k):
        tested += 1
        if single[i]:
            consider((i,), int(single[i]), int(moon[M[:, i]].sum()))
    if max_size >= 2:
        for i in range(k):
            idx_i = np.flatnonzero(M[:, i])
            if not len(idx_i):
                tested += k - i - 1
                continue
            sub = M[idx_i]
            ms = moon[idx_i].astype(np.int64)
            cnt = sub.sum(0)
            mc = ms @ sub
            for j in range(i + 1, k):
                tested += 1
                n = int(cnt[j])
                if skip_redundant and (n == single[i] or n == single[j]):
                    continue
                consider((i, j), n, int(mc[j]))
            if max_size >= 3:
                for j in range(i + 1, k):
                    nij = int(cnt[j])
                    if nij < min_samples:
                        tested += k - j - 1
                        continue
                    sel = sub[:, j]
                    sub2 = sub[sel]
                    ms2 = ms[sel]
                    c2 = sub2.sum(0)
                    m2 = ms2 @ sub2
                    for l in range(j + 1, k):
                        tested += 1
                        n = int(c2[l])
                        if skip_redundant and (n == nij or n == pair[i, l] or n == pair[j, l]):
                            continue
                        consider((i, j, l), n, int(m2[l]))
    rows = []
    parts, pdesc = _period_masks(v['evalDate'].astype(str).values) if 'evalDate' in v.columns else ([], '')
    base['parts'] = pdesc
    for combo, n, mn in hitsz[1] + hitsz[2] + hitsz[3]:
        m = np.all(M[:, list(combo)], axis=1)
        r = ret[m & moon]
        pct = mn / n * 100
        rows.append({'條件組合': ' ＋ '.join(names[i] for i in combo), '條件數': len(combo), '樣本數': n,
                     '飆股次數': mn, '飆股比例%': round(pct, 1), '飆股平均漲幅%': round(r.mean(), 1),
                     '倍數(vs基準)': round(pct / base['pct'], 2) if base['pct'] > 0 else None})
        if parts:
            for lbl, hm in parts:
                nn = int((m & hm).sum())
                rows[-1][f'飆股比例({lbl})%'] = round((m & hm & moon).sum() / nn * 100, 1) if nn else None
    out = pd.DataFrame(rows)
    if len(out):
        out = out.sort_values('飆股比例%', ascending=False, kind='mergesort').reset_index(drop=True)
    return out, tested, base


# 擇時型因子：這些條件本身描述的是「大盤／整體位置」，含這些條件的高勝率組合，勝率多半來自
# 「出現在大盤反彈的日子」（2026-09-27 台股回測：扣掉同日大盤後超額報酬≈0），
# 適合拿來判斷大盤是否落底，不適合當選股依據。
TIMING_FACTORS = {'布林通道低檔(≤20%)', '大盤跌破20日均線', '大盤跌破60日均線', '類股跌破20日均線', '類股跌破60日均線',
                  'VIX≥30(恐慌)', 'VIX≥25(偏高)', 'VIX<15(過度樂觀)'}


def is_timing_combo(combo):
    return any(c in TIMING_FACTORS for c in combo)


def combo_type_label(combo):
    return '擇時型' if is_timing_combo(combo) else ''


def pinned_combo_stats(df, combos, winrates, h, stats_fmt=None, type_label=None):
    """指定組合在目前回測資料的表現；多了同日超額報酬、t值(同日調整)與「判讀」（選股有效／擇時／無效）"""
    col = f'ret{h}d'
    valid = df[col].notna().values
    v = df[valid]
    flags = {kk: pd.Series(ff.values[valid]) for kk, ff in build_condition_flags(df).items()}
    ret_all = v[col].values.astype(float)
    exr = ret_all - (v.groupby('evalDate')[col].transform('mean').values.astype(float)
                     if 'evalDate' in v.columns else ret_all.mean())
    out = []
    for combo in combos:
        key = ' ＋ '.join(combo)
        star = '⭐ ' if ('KDJ近3日內黃金交叉' in combo and '晨星剛形成' in combo) else ''
        rec_txt = stats_fmt(key) if stats_fmt else format_winrates(winrates.get(key))
        row = {'條件組合': star + key, '類型': type_label or combo_type_label(combo), '樣本數': 0, '歷史記錄': rec_txt,
               f'{h}日平均報酬%': None, f'{h}日勝率%': None, '同日超額報酬%': None, 't值(同日調整)': None,
               '判讀': '', '備註': ''}
        miss = [c for c in combo if c not in flags]
        if miss:
            row['備註'] = '缺少欄位（可能沒勾選對應的可選資料）：' + '、'.join(miss)
            out.append(row)
            continue
        m = np.logical_and.reduce([flags[c].values for c in combo])
        r = v[col].values[m]
        row['樣本數'] = int(m.sum())
        if not len(r):
            row['備註'] = '目前回測資料裡沒有符合這個組合的樣本'
        else:
            row[f'{h}日平均報酬%'] = round(r.mean(), 2)
            row[f'{h}日勝率%'] = round((r > 0).mean() * 100, 1)
            ex = exr[m]
            exm = ex.mean()
            sd = ex.std(ddof=1) if len(ex) > 1 else 0
            t = exm / (sd / math.sqrt(len(ex))) if sd > 0 else None
            row['同日超額報酬%'] = round(exm, 2)
            row['t值(同日調整)'] = round(t, 2) if t is not None else None
            if len(r) < 30:
                row['判讀'] = '樣本不足'
            elif t is not None and t >= 2:
                row['判讀'] = '✅ 選股有效'
            elif row[f'{h}日勝率%'] >= 60:
                row['判讀'] = '⏱ 擇時（勝率來自大盤）'
            else:
                row['判讀'] = '❌ 無效'
            row['備註'] = '' if len(r) >= 50 else '⚠️樣本數偏少，僅供參考'
        out.append(row)
    return pd.DataFrame(out)


def format_stockpick_stats(st_):
    if not st_:
        return ''
    return '　｜　'.join(f"{h}日：{e['n']}筆 勝率{e['win']}% 同日超額{e['ex']:+.2f}% t={e['t']}"
                        for h, e in sorted(st_.items(), key=lambda kv: int(kv[0])))


def format_winrates(wr):
    if not wr:
        return ''
    return ' / '.join(f"{h}日{wr[str(h)]}%" for h in (5, 10, 20) if str(h) in wr and wr[str(h)] is not None)


def format_moonshot_stats(st_):
    if not st_:
        return ''
    parts = []
    for h in (5, 10, 20):
        e = st_.get(str(h))
        if e:
            parts.append(f"{h}日：{e['n']}筆中{e['moonshotN']}次飆股({e['pct']}%)，平均漲幅+{e['avg']}%")
    return '　｜　'.join(parts)


# ════════════════════════════════════════════════════════════════════
#  Financial Modeling Prep (FMP) 資料抓取
#  所有請求都經過同一個滑動視窗限流器（預設 280 次/分鐘，Starter 方案上限 300），
#  多執行緒平行查詢時也不會超過。
# ════════════════════════════════════════════════════════════════════
import threading
from concurrent.futures import ThreadPoolExecutor

FMP_BASE = 'https://financialmodelingprep.com/stable'
RATE_LIMIT_PER_MIN = 280
MARKET_SCAN_CONCURRENCY = 20
_http = requests.Session()
_tls = threading.local()


def _session():
    """每個執行緒各用一個 Session（requests.Session 跨執行緒共用不保證安全，平行回測時可能卡住）"""
    s = getattr(_tls, 's', None)
    if s is None:
        s = requests.Session()
        ad = requests.adapters.HTTPAdapter(pool_connections=2, pool_maxsize=4)
        s.mount('https://', ad)
        s.mount('http://', ad)
        _tls.s = s
    return s
_rl_lock = threading.Lock()
_rl_times = []


def set_rate_limit(n):
    global RATE_LIMIT_PER_MIN
    RATE_LIMIT_PER_MIN = int(n)


def rate_limit_acquire():
    while True:
        with _rl_lock:
            now = time.time()
            while _rl_times and now - _rl_times[0] >= 60:
                _rl_times.pop(0)
            if len(_rl_times) < RATE_LIMIT_PER_MIN:
                _rl_times.append(now)
                return
            wait = 60 - (now - _rl_times[0]) + 0.02
        time.sleep(max(wait, 0.05))


def to_fmp_symbol(sid):
    """S&P500 清單裡的 BRK.B / BF.B，FMP 慣例用「-」"""
    return sid.replace('.', '-')


def fmp_get(path, params, token, timeout=(10, 25), retries=2):
    """連線逾時／中斷、429（超過每分鐘上限）、5xx 會自動重試 2 次（間隔遞增）"""
    for attempt in range(retries + 1):
        rate_limit_acquire()
        try:
            r = _session().get(FMP_BASE + path, params={**params, 'apikey': token}, timeout=timeout)
        except (requests.Timeout, requests.ConnectionError) as ex:
            if attempt < retries:
                time.sleep(2 * (attempt + 1))
                continue
            raise RuntimeError(f'連線逾時／中斷（{type(ex).__name__}）')
        if r.status_code in (429, 500, 502, 503, 504) and attempt < retries:
            time.sleep(5 * (attempt + 1) if r.status_code == 429 else 2 * (attempt + 1))
            continue
        break
    try:
        j = r.json()
    except Exception:  # noqa
        j = None
    if r.status_code != 200:
        msg = (j.get('Error Message') or j.get('error') or j.get('message')) if isinstance(j, dict) else None
        raise RuntimeError(msg or f'HTTP {r.status_code}：{r.text[:200]}')
    if isinstance(j, dict) and j.get('Error Message'):
        raise RuntimeError(j['Error Message'])
    return j


# 2026-12-10 成分股自動更新：有 FMP Key 時從 FMP 抓最新 S&P500／Nasdaq-100 名單（12 小時快取），
#   抓不到（方案不支援、網路錯誤、筆數異常）就沿用程式內建清單
INDEX_LIST_SRC = {'sp500': '內建清單', 'ndx': '內建清單'}


def _fmp_sym_to_list(sym):
    s = str(sym).upper().strip()
    return re.sub(r'^([A-Z]+)-([A-Z])$', r'\1.\2', s)   # BRK-B → BRK.B（與內建清單一致）


def fetch_index_lists(token):
    """回傳 {'sp500': (代號list, {代號: 名稱}) 或 錯誤字串, 'ndx': 同上}"""
    out = {}
    for key, path, lo, hi in (('sp500', '/sp500-constituent', 480, 520), ('ndx', '/nasdaq-constituent', 95, 110)):
        try:
            j = fmp_get(path, {}, token)
            rows = [r for r in (j or []) if isinstance(r, dict) and r.get('symbol')]
            syms = list(dict.fromkeys(_fmp_sym_to_list(r['symbol']) for r in rows))
            if not lo <= len(syms) <= hi:
                out[key] = f'筆數異常（{len(syms)}）'
                continue
            out[key] = (syms, {_fmp_sym_to_list(r['symbol']): r.get('name') or '' for r in rows})
        except Exception as ex:  # noqa
            out[key] = str(ex)[:120]
    return out


def apply_index_lists(res):
    """就地更新全域清單（CONSTANTS()／K 拿到的是同一個 list，全部跟著更新）"""
    today = dt.date.today().strftime('%m/%d')
    for key, lst in (('sp500', SP500_LIST), ('ndx', NASDAQ100_LIST)):
        v = res.get(key)
        if isinstance(v, tuple):
            old = set(lst)
            lst[:] = v[0]
            if key == 'sp500':
                for k_, n_ in v[1].items():
                    if n_ and k_ not in SP500_NAMES:
                        SP500_NAMES[k_] = n_
            add_, rm_ = sorted(set(lst) - old), sorted(old - set(lst))
            INDEX_LIST_SRC[key] = (f'FMP {today}（{len(lst)} 檔'
                                   + (f'；新增 {", ".join(add_[:8])}{"…" if len(add_) > 8 else ""}' if add_ else '')
                                   + (f'；移除 {", ".join(rm_[:8])}{"…" if len(rm_) > 8 else ""}' if rm_ else '') + '）')
        elif v:
            INDEX_LIST_SRC[key] = f'內建清單（FMP 抓取失敗：{v}）'


def _ds(d):
    return d.isoformat()


def fetch_price(sid, token, days=None, start=None, end=None):
    """end：只抓到這一天（2026-12-01 長期回測用，2008～2016 段不用把之後十年的股價都抓回來）"""
    st_ = start or (dt.date.today() - dt.timedelta(days=days))
    end = end or dt.date.today()
    j = fmp_get('/historical-price-eod/full', dict(symbol=to_fmp_symbol(sid), **{'from': _ds(st_), 'to': _ds(end)}), token)
    rows = j if isinstance(j, list) else (j or {}).get('historical')
    if not rows:
        raise RuntimeError('無資料（可能代號錯誤，或 API 額度已用完）')
    out = [dict(date=str(r['date'])[:10], open=float(r['open']), high=float(r['high']), low=float(r['low']),
                close=float(r['close']), volume=float(r.get('volume') or 0)) for r in rows]
    out = [r for r in out if r['close'] > 0 and r['high'] > 0 and r['low'] > 0]   # 0價（無成交／暫停交易）的日子會讓指標失真
    out.sort(key=lambda r: r['date'])
    return out



def fetch_price_raw_map(sid, token, start, end):
    """2026-12-02 未還原分割的收盤價與成交量 {日期: (收盤, 成交量)}：長期回測的最低股價／成交金額門檻要用「當時的真實股價」，
    不然還原分割後的早年股價很低（例：NVDA 2009 年還原後約 $0.2、AAPL 約 $3），會被「最低股價 10 美元」整檔篩掉"""
    j = fmp_get('/historical-price-eod/non-split-adjusted', dict(symbol=to_fmp_symbol(sid), **{'from': _ds(start), 'to': _ds(end)}), token)
    rows = j if isinstance(j, list) else (j or {}).get('historical') or []
    out = {}
    for r in rows:
        try:
            c = float(r.get('adjClose') or r.get('close') or 0)   # 這個端點的欄位名稱是 adjClose，但內容是未還原分割的價格
            if c > 0:
                out[str(r['date'])[:10]] = (c, float(r.get('volume') or 0))
        except Exception:  # noqa
            pass
    return out


BENCHMARK_ID = 'SPY'


def fetch_benchmark(token, days, bid=BENCHMARK_ID):
    rows = fetch_price(bid, token, days)
    return Benchmark([dict(date=r['date'], close=r['close']) for r in rows])


# ── 類股狀態濾網：FMP sector → SPDR 類股 ETF ──
SECTOR_ETF_MAP = {
    'Technology': 'XLK', 'Information Technology': 'XLK', 'Financial Services': 'XLF', 'Financials': 'XLF',
    'Energy': 'XLE', 'Healthcare': 'XLV', 'Health Care': 'XLV', 'Consumer Cyclical': 'XLY',
    'Consumer Discretionary': 'XLY', 'Consumer Defensive': 'XLP', 'Consumer Staples': 'XLP',
    'Industrials': 'XLI', 'Basic Materials': 'XLB', 'Materials': 'XLB', 'Utilities': 'XLU',
    'Real Estate': 'XLRE', 'Communication Services': 'XLC',
}
_profile_cache = {}
_sector_bm_cache = {}


# ── 下一個財報公布日 ──
# 先用 /earnings-calendar 一次抓未來約150天全市場的財報日（每次最多90天，分兩段），
# 清單裡找不到的個股再用 /earnings?symbol= 單檔補抓（ETF 等沒有財報的會顯示「--」）。
EARNINGS_DAYS_AHEAD = 150


def _earn_item(x):
    d = str(x.get('date') or '')[:10]
    t = str(x.get('time') or '').lower()
    return dict(date=d, time=('盤前' if t == 'bmo' else ('盤後' if t == 'amc' else '')),
                epsEst=x.get('epsEstimated'), revEst=x.get('revenueEstimated'))


def fetch_earnings_calendar(token, days_ahead=EARNINGS_DAYS_AHEAD):
    """回傳 {FMP代號: {date, time, epsEst, revEst}}（只留今天以後最近的一次）；整段失敗時丟出例外"""
    today = dt.date.today()
    last = today + dt.timedelta(days=days_ahead)
    out, start, ok = {}, today, False
    while start <= last:
        end = min(start + dt.timedelta(days=89), last)
        try:
            j = fmp_get('/earnings-calendar', {'from': _ds(start), 'to': _ds(end)}, token)
            ok = True
        except Exception:  # noqa
            j = None
        for x in (j if isinstance(j, list) else []):
            sym = str(x.get('symbol') or '').upper()
            it = _earn_item(x)
            if sym and it['date'] >= _ds(today) and (sym not in out or it['date'] < out[sym]['date']):
                out[sym] = it
        start = end + dt.timedelta(days=1)
    if not ok:
        raise RuntimeError('財報行事曆讀取失敗')
    return out


def fetch_next_earnings(sid, token):
    """單檔補抓：/earnings 含未來預定的財報（epsActual 為空），取今天以後最近的一次"""
    j = fmp_get('/earnings', dict(symbol=to_fmp_symbol(sid), limit=12), token)
    today = _ds(dt.date.today())
    fut = sorted((_earn_item(x) for x in (j if isinstance(j, list) else []) if str(x.get('date') or '')[:10] >= today),
                 key=lambda it: it['date'])
    return fut[0] if fut else None


def fetch_earnings_hist(sid, token, limit=24):
    """/earnings 歷史（含未來預定），回傳依日期排序的 [{date, act, est}]；act 為空＝還沒公布"""
    j = fmp_get('/earnings', dict(symbol=to_fmp_symbol(sid), limit=limit), token)
    out = []
    for x in (j if isinstance(j, list) else []):
        d = str(x.get('date') or '')[:10]
        if len(d) < 10:
            continue

        def f(v):
            try:
                return float(v) if v is not None else None
            except Exception:  # noqa
                return None
        out.append(dict(date=d, act=f(x.get('epsActual')), est=f(x.get('epsEstimated')),
                        ract=f(x.get('revenueActual')), rest=f(x.get('revenueEstimated')), raw=x))
    out.sort(key=lambda h: h['date'])
    return out


def next_earnings_from_hist(hist):
    today = _ds(dt.date.today())
    fut = [h for h in hist if h['date'] >= today]
    return _earn_item(fut[0]['raw']) if fut else None


def earnings_feats(b, e, hist):
    """截至第 e 根K棒（含）最近一次「已公布」的財報（日期≤當天且有實際EPS），只用當時已知的資料：
    epsSurprise＝(實際EPS−預估EPS)÷|預估|×100（限 ±500）；earnDays＝距財報日的交易日數；
    earnGap20＝財報反應日（財報當天或隔天）向上跳空、且距今≤20個交易日。沒有財報資料時全部 None"""
    out = dict(epsSurprise=None, earnDays=None, earnGap20=None, revSurprise=None, earnNext=None)
    if not hist or e < 1:
        return out
    ds = b.date[e]
    nxt = next((h['date'] for h in hist if h['date'] > ds), None)   # 距下次財報幾個交易日（財報日通常幾週前就公告）
    if nxt:
        bd = int(np.busday_count(ds, nxt))
        out['earnNext'] = bd if bd <= 90 else None
    past = [h for h in hist if h['date'] <= ds and h['act'] is not None]
    if not past:
        return out
    last = past[-1]
    import bisect
    k = bisect.bisect_left(b.date, last['date'])
    if k > e:
        return out
    out['earnDays'] = e - k
    if last['est'] is not None and abs(last['est']) > 1e-9:
        out['epsSurprise'] = max(-500.0, min(500.0, (last['act'] - last['est']) / abs(last['est']) * 100))
    gap = any(1 <= j <= e and b.low[j] > b.high[j - 1] for j in (k, k + 1))
    out['earnGap20'] = int(gap and (e - k) <= 20)
    ra, re_ = last.get('ract'), last.get('rest')
    if ra is not None and re_ is not None and abs(re_) > 1e-9:   # 營收驚喜（%，限 ±100）
        out['revSurprise'] = max(-100.0, min(100.0, (ra - re_) / abs(re_) * 100))
    return out


# ── 2026-10-20 美股新增：分析師目標價（/price-target-news 逐筆：日期、機構、目標價；只用「當時」已發布的）──
PT_KEYS = ('ptUpside', 'ptFirms90', 'ptRevNet30')


def fetch_pt_hist(sid, token, since, page_size=100, max_pages=20):
    """/price-target-news 逐頁抓到 since（含）以前為止 → 依日期排序 [{date, firm, pt}]；pt 優先用 adjPriceTarget（已還原分割）"""
    out = []
    for pg in range(max_pages):
        j = fmp_get('/price-target-news', dict(symbol=to_fmp_symbol(sid), page=pg, limit=page_size), token)
        j = j if isinstance(j, list) else []
        oldest = None
        for x in j:
            d = str(x.get('publishedDate') or '')[:10]
            if len(d) < 10:
                continue
            oldest = d if oldest is None or d < oldest else oldest
            try:
                p = float(x.get('adjPriceTarget') or x.get('priceTarget') or 0)
            except Exception:  # noqa
                p = 0
            firm = str(x.get('analystCompany') or x.get('newsPublisher') or x.get('analystName') or '').strip()
            if p > 0 and firm:
                out.append(dict(date=d, firm=firm, pt=p))
        if len(j) < page_size or oldest is None or oldest < since:
            break
    out.sort(key=lambda h: h['date'])
    return out


def pt_feats(b, e, hist, inclusive=False):
    """截至第 e 根K棒：ptUpside＝近90日各機構「最新一筆」目標價的平均 ÷ 收盤 −1（%，至少3家）；
    ptFirms90＝近90日給目標價的機構數；ptRevNet30＝近30日調整：同一機構比上一次調高的家數 − 調低的家數。
    回測只用評估日「之前」發布的（inclusive=False，避免盤後發布的偷看）；批次分析含當天。沒有任何更早的目標價時全部 None"""
    out = dict(ptUpside=None, ptFirms90=None, ptRevNet30=None)
    if not hist:
        return out
    ds = b.date[e]
    past = [h for h in hist if (h['date'] <= ds if inclusive else h['date'] < ds)]
    if not past:
        return out
    d0 = dt.date.fromisoformat(ds)
    c90, c30 = _ds(d0 - dt.timedelta(days=90)), _ds(d0 - dt.timedelta(days=30))
    last, rev, prev = {}, 0, {}
    for h in past:
        p0 = prev.get(h['firm'])
        if h['date'] >= c30 and p0 is not None and h['pt'] != p0:
            rev += 1 if h['pt'] > p0 else -1
        prev[h['firm']] = h['pt']
        if h['date'] >= c90:
            last[h['firm']] = h['pt']
    out['ptFirms90'] = len(last)
    out['ptRevNet30'] = rev
    if len(last) >= 3 and b.close[e]:
        out['ptUpside'] = (sum(last.values()) / len(last) / b.close[e] - 1) * 100
    return out


# ── 2026-10-20 美股新增：評等升降、內部人買進、流通股數變化、VIX（都只用「當時」已公布的資料）──
EV_KEYS = ('revSurprise', 'shsChg1y', 'gUp30', 'gDn30', 'insBuyN90', 'insBuyVal90', 'vix')
VIX_ID = '^VIX'


def fetch_div_hist(sid, token):
    """2026-11-20 除息紀錄 → {除息日: 每股現金股利（已依分割調整）}；回測算含息報酬用（每檔多1次API）"""
    try:
        j = fmp_get('/dividends', dict(symbol=to_fmp_symbol(sid)), token)
    except Exception:  # noqa
        return {}
    out = {}
    for r in j if isinstance(j, list) else []:
        d = str(r.get('date') or '')[:10]
        try:
            v = float(r.get('adjDividend') if r.get('adjDividend') is not None else r.get('dividend'))
        except Exception:  # noqa
            continue
        if len(d) == 10 and v > 0:
            out[d] = out.get(d, 0.0) + v
    return out


def fetch_mcap_hist(sid, token, start, end=None):
    """2026-11-20 歷史市值 → 依日期排序的 [(日期, 市值十億美元)]；每檔多1次API（FMP 單次最多約5000筆）"""
    try:
        j = fmp_get('/historical-market-capitalization', dict(symbol=to_fmp_symbol(sid), limit=5000, **{'from': start, 'to': end or _ds(dt.date.today())}), token)
    except Exception:  # noqa
        return []
    out = []
    for r in j if isinstance(j, list) else []:
        d = str(r.get('date') or '')[:10]
        try:
            v = float(r.get('marketCap'))
        except Exception:  # noqa
            continue
        if len(d) == 10 and v > 0:
            out.append((d, v / 1e9))
    out.sort()
    return out


def mcap_asof(h, ds):
    i = bisect.bisect_right([x[0] for x in h], ds) - 1 if h else -1
    return h[i][1] if i >= 0 and ds_days(h[i][0], ds) <= 10 else None


def ds_days(a, b):
    return (dt.date.fromisoformat(b) - dt.date.fromisoformat(a)).days


_DELIST_BAD = re.compile(r'acquisition|spac|warrant|\bunits?\b|\brights?\b|\bfund\b|\betf\b|\bnotes?\b|preferred|depositary|trust\b|capital corp|merger', re.I)


def fetch_delisted(token, since, until, max_pages=300):
    """2026-11-20 存活者偏差修正：FMP /delisted-companies 逐頁抓 → NYSE／NASDAQ／AMEX、在 since 之後才下市、until 之前已上市的普通股；
    排除 SPAC／權證／單位／特別股／基金類（名稱判斷）。回傳 [dict(id, name, delisted)]"""
    out, seen = [], set()
    for pg in range(max_pages):
        try:
            j = fmp_get('/delisted-companies', dict(page=pg, limit=100), token)
        except Exception:  # noqa
            break
        j = j if isinstance(j, list) else []
        if not j:
            break
        old = 0
        for r in j:
            sym, nm = str(r.get('symbol') or ''), str(r.get('companyName') or '')
            dd_, ip = str(r.get('delistedDate') or '')[:10], str(r.get('ipoDate') or '')[:10]
            if dd_ and dd_ < since:
                old += 1
                continue
            if (not sym or sym in seen or not dd_ or str(r.get('exchange') or '').upper() not in ('NYSE', 'NASDAQ', 'AMEX', 'NYSE AMERICAN', 'NYSEAMERICAN')
                    or (ip and ip > until) or not re.fullmatch(r'[A-Z]{1,5}', sym) or _DELIST_BAD.search(nm)):
                continue
            seen.add(sym)
            out.append(dict(id=sym, name=nm or sym, delisted=dd_))
        if old == len(j):   # 整頁都早於 since（清單依下市日新→舊）
            break
    return out


def fetch_shares_hist(sid, token, limit=24):
    """季報加權平均流通股數 → [(可得日, 期末日, 股數)]；可得日用 filingDate，沒有就用期末＋45天"""
    j = fmp_get('/income-statement', dict(symbol=to_fmp_symbol(sid), period='quarter', limit=limit), token)
    out = []
    for r in j if isinstance(j, list) else []:
        d = str(r.get('date') or '')[:10]
        sh = r.get('weightedAverageShsOutDil') or r.get('weightedAverageShsOut')
        try:
            sh = float(sh)
        except Exception:  # noqa
            continue
        if len(d) < 10 or not sh > 0:
            continue
        fd = str(r.get('filingDate') or r.get('acceptedDate') or '')[:10]
        av = fd if len(fd) == 10 else _ds(dt.date.fromisoformat(d) + dt.timedelta(days=45))
        out.append((av, d, sh))
    out.sort()
    return out


def shares_feats(ds, hist, inclusive=False):
    """shsChg1y＝最新一季（已公布）流通股數比一年前同季（期末日差 300～430 天）變化 %"""
    if not hist:
        return {'shsChg1y': None}
    known = [h for h in hist if (h[0] <= ds if inclusive else h[0] < ds)]
    if not known:
        return {'shsChg1y': None}
    cur = max(known, key=lambda h: h[1])
    d1 = dt.date.fromisoformat(cur[1])
    old = [h for h in known if 300 <= (d1 - dt.date.fromisoformat(h[1])).days <= 430]
    if not old:
        return {'shsChg1y': None}
    o = min(old, key=lambda h: abs((d1 - dt.date.fromisoformat(h[1])).days - 365))
    chg = (cur[2] / o[2] - 1) * 100
    return {'shsChg1y': chg if abs(chg) <= 40 else None}   # 超過±40%多半是分割／反分割（股數沒還原），不算


# ── 2026-11-02 美股新增：財報品質＋P/E 位階（季報 income／balance／cash-flow，都用 filingDate「當時已公布」）──
FQ_KEYS = ('pe', 'pePct', 'peLoss', 'roe', 'gmYoY', 'gmUp2', 'fcfYld', 'accr', 'fscore', 'gpa')   # 2026-11-20 加 Piotroski F 分數、毛利／總資產


def _fq_num(r, *ks):
    for k in ks:
        try:
            v = float(r.get(k))
            if math.isfinite(v):
                return v
        except Exception:  # noqa
            pass
    return None


def fetch_fin_hist(sid, token, limit=24):
    """三張季報合併 → 依期末日排序的 [{av 可得日, d 期末日, eps, ni, rev, gp, sh, eq, ta, ocf, capex}]；每檔 3 次查詢"""
    sym = to_fmp_symbol(sid)
    inc = fmp_get('/income-statement', dict(symbol=sym, period='quarter', limit=limit), token)
    bal = fmp_get('/balance-sheet-statement', dict(symbol=sym, period='quarter', limit=limit), token)
    cf = fmp_get('/cash-flow-statement', dict(symbol=sym, period='quarter', limit=limit), token)
    q = {}
    for src, fn in ((inc, lambda r: dict(eps=_fq_num(r, 'epsDiluted', 'epsdiluted', 'eps'), ni=_fq_num(r, 'netIncome'),
                                          rev=_fq_num(r, 'revenue'), gp=_fq_num(r, 'grossProfit'),
                                          sh=_fq_num(r, 'weightedAverageShsOutDil', 'weightedAverageShsOut'))),
                    (bal, lambda r: dict(eq=_fq_num(r, 'totalStockholdersEquity', 'totalEquity'), ta=_fq_num(r, 'totalAssets'),
                                         ltd=_fq_num(r, 'longTermDebt'), ca=_fq_num(r, 'totalCurrentAssets'),
                                         cl=_fq_num(r, 'totalCurrentLiabilities'))),
                    (cf, lambda r: dict(ocf=_fq_num(r, 'operatingCashFlow', 'netCashProvidedByOperatingActivities'),
                                        capex=_fq_num(r, 'capitalExpenditure')))):
        for r in src if isinstance(src, list) else []:
            d = str(r.get('date') or '')[:10]
            if len(d) < 10:
                continue
            fd = str(r.get('filingDate') or r.get('acceptedDate') or '')[:10]
            av = fd if len(fd) == 10 else _ds(dt.date.fromisoformat(d) + dt.timedelta(days=45))
            x = q.setdefault(d, dict(d=d, av=av))
            x['av'] = max(x['av'], av)
            x.update({k: v for k, v in fn(r).items() if v is not None})
    return sorted(q.values(), key=lambda x: x['d'])


def _ttm(qs, k):
    v = [x.get(k) for x in qs[-4:]]
    return sum(v) if len(v) == 4 and all(a is not None for a in v) else None


def piotroski_f(ks):
    """2026-11-20 Piotroski F 分數（0～9）：近四季 vs 再前四季（要 8 季、期末日跨度約一年）；資料不足回傳 None。
    獲利：ROA>0、營業現金流>0、ROA上升、現金流>淨利；財務：長債／資產下降、流動比率上升、沒增發股票；效率：毛利率上升、資產週轉率上升"""
    if not ks or len(ks) < 8:
        return None
    c, p = ks[-4:], ks[-8:-4]
    try:
        if not 300 <= (dt.date.fromisoformat(c[-1]['d']) - dt.date.fromisoformat(p[-1]['d'])).days <= 430:
            return None
    except Exception:  # noqa
        return None
    tt = lambda q, k: sum(x[k] for x in q) if all(x.get(k) is not None for x in q) else None
    ni, ni0, cf, rv, rv0, gp, gp0 = tt(c, 'ni'), tt(p, 'ni'), tt(c, 'ocf'), tt(c, 'rev'), tt(p, 'rev'), tt(c, 'gp'), tt(p, 'gp')
    ta, ta0 = c[-1].get('ta'), p[-1].get('ta')
    if ni is None or cf is None or not ta or ta <= 0:
        return None
    f = int(ni > 0) + int(cf > 0) + int(cf > ni)
    if ni0 is not None and ta0 and ta0 > 0:
        f += int(ni / ta > ni0 / ta0)
        f += int((c[-1].get('ltd') or 0) / ta < (p[-1].get('ltd') or 0) / ta0)
        if rv and rv0:
            f += int(rv / ta > rv0 / ta0)
    if c[-1].get('ca') and c[-1].get('cl') and p[-1].get('ca') and p[-1].get('cl'):
        f += int(c[-1]['ca'] / c[-1]['cl'] > p[-1]['ca'] / p[-1]['cl'])
    if c[-1].get('sh') and p[-1].get('sh'):
        f += int(c[-1]['sh'] <= p[-1]['sh'] * 1.005)
    if gp is not None and gp0 is not None and rv and rv0:
        f += int(gp / rv > gp0 / rv0)
    return f


def fin_feats_series(b, hist, inclusive=False):
    """每根K棒「當時已公布」的近四季：回傳 (pe 陣列, 取特徵的函式 f(e))；P/E＝收盤 ÷ 近四季 EPS 合計"""
    n = b.n
    hist = sorted(hist or [], key=lambda x: x['av'])
    pe = [None] * n
    known_at = [None] * n
    j, known, ks, eps = 0, [], None, None
    for e in range(n):
        ds = b.date[e]
        grew = False
        while j < len(hist) and (hist[j]['av'] <= ds if inclusive else hist[j]['av'] < ds):
            known.append(hist[j])
            j += 1
            grew = True
        if grew:   # 有新季報才重算（同一份清單給之後每根K棒共用）
            ks = sorted(known, key=lambda x: x['d'])
            eps = _ttm(ks, 'eps')
        if ks:
            known_at[e] = ks
            if eps is not None and eps > 0 and b.close[e]:
                pe[e] = b.close[e] / eps
    def f(e):
        out = dict.fromkeys(FQ_KEYS)
        ks = known_at[e]
        if not ks:
            return out
        eps = _ttm(ks, 'eps')
        if eps is not None:
            out['peLoss'] = int(eps <= 0)
            out['pe'] = pe[e]
        if pe[e] is not None:
            win = [v for v in pe[max(0, e - 750):e + 1] if v is not None]
            if len(win) >= 250:
                out['pePct'] = sum(1 for v in win if v <= pe[e]) / len(win) * 100
        ni, ocf, cap = _ttm(ks, 'ni'), _ttm(ks, 'ocf'), _ttm(ks, 'capex')
        last = ks[-1]
        eq, ta, sh = last.get('eq'), last.get('ta'), last.get('sh')
        if ni is not None and eq and eq > 0:
            out['roe'] = ni / eq * 100
        if ocf is not None and cap is not None and sh and b.close[e]:
            out['fcfYld'] = (ocf - abs(cap)) / (sh * b.close[e]) * 100
        if ni is not None and ocf is not None and ta and ta > 0:
            out['accr'] = (ni - ocf) / ta * 100

        def gm(x):
            return x['gp'] / x['rev'] * 100 if x.get('gp') is not None and x.get('rev') else None

        def yoy(i):   # 第 i 季（-1＝最新）毛利率比一年前同季（期末日差 300～430 天）
            if len(ks) < -i:
                return None
            cur = ks[i]
            d1 = dt.date.fromisoformat(cur['d'])
            old = [x for x in ks if 300 <= (d1 - dt.date.fromisoformat(x['d'])).days <= 430]
            if not old or gm(cur) is None:
                return None
            o = min(old, key=lambda x: abs((d1 - dt.date.fromisoformat(x['d'])).days - 365))
            return gm(cur) - gm(o) if gm(o) is not None else None
        gp4 = _ttm(ks, 'gp')
        if gp4 is not None and ta and ta > 0:
            out['gpa'] = gp4 / ta * 100   # 2026-11-20 毛利／總資產（Novy-Marx 獲利能力）
        out['fscore'] = piotroski_f(ks)
        g1, g2 = yoy(-1), yoy(-2)
        out['gmYoY'] = g1
        if g1 is not None and g2 is not None:
            out['gmUp2'] = int(g1 > 0 and g2 > 0)
        return out
    return pe, f


def fetch_grades_hist(sid, token):
    """/grades 評等異動 → [{date, firm, act}]；act：+1 升評、-1 降評、0 維持／新增"""
    j = fmp_get('/grades', dict(symbol=to_fmp_symbol(sid), limit=1000), token)
    out = []
    for x in j if isinstance(j, list) else []:
        d = str(x.get('date') or '')[:10]
        if len(d) < 10:
            continue
        a = str(x.get('action') or '').lower()
        out.append(dict(date=d, firm=str(x.get('gradingCompany') or ''), act=1 if 'up' in a else (-1 if 'down' in a else 0)))
    out.sort(key=lambda h: h['date'])
    return out


def grade_feats(ds, hist, inclusive=False):
    """gUp30／gDn30＝近30日升評／降評家數；評等歷史最早一筆晚於當天 → None"""
    if not hist or (hist[0]['date'] > ds):
        return {'gUp30': None, 'gDn30': None}
    c30 = _ds(dt.date.fromisoformat(ds) - dt.timedelta(days=30))
    w = [h for h in hist if h['date'] >= c30 and (h['date'] <= ds if inclusive else h['date'] < ds)]
    return {'gUp30': sum(1 for h in w if h['act'] > 0), 'gDn30': sum(1 for h in w if h['act'] < 0)}


def fetch_insider_hist(sid, token, since, page_size=100, max_pages=10):
    """/insider-trading/search 逐頁抓到 since 為止 → 公開市場買進（P-Purchase）[{date(申報日), who, val}]；
    另回傳實際涵蓋到的最早申報日（判斷「當時有沒有資料」）"""
    out, oldest_all = [], None
    for pg in range(max_pages):
        j = fmp_get('/insider-trading/search', dict(symbol=to_fmp_symbol(sid), page=pg, limit=page_size), token)
        j = j if isinstance(j, list) else []
        oldest = None
        for x in j:
            d = str(x.get('filingDate') or x.get('transactionDate') or '')[:10]
            if len(d) < 10:
                continue
            oldest = d if oldest is None or d < oldest else oldest
            tt_ = str(x.get('transactionType') or '')
            if not tt_.upper().startswith('P'):
                continue
            try:
                val = float(x.get('securitiesTransacted') or 0) * float(x.get('price') or 0)
            except Exception:  # noqa
                val = 0.0
            out.append(dict(date=d, who=str(x.get('reportingName') or x.get('reportingCik') or ''), val=val))
        if oldest:
            oldest_all = oldest if oldest_all is None or oldest < oldest_all else oldest_all
        if len(j) < page_size or oldest is None or oldest < since:
            break
    out.sort(key=lambda h: h['date'])
    return out, oldest_all


def insider_feats(ds, ih, inclusive=False):
    """insBuyN90＝近90日（依申報日）公開市場買進的不同內部人數；insBuyVal90＝買進金額（美元）"""
    hist, oldest = ih if ih else ([], None)
    if oldest is None or oldest > ds:
        return {'insBuyN90': None, 'insBuyVal90': None}
    c90 = _ds(dt.date.fromisoformat(ds) - dt.timedelta(days=90))
    w = [h for h in hist if h['date'] >= c90 and (h['date'] <= ds if inclusive else h['date'] < ds)]
    return {'insBuyN90': len({h['who'] for h in w}), 'insBuyVal90': sum(h['val'] for h in w)}


def fetch_vix(token, days):
    try:
        rows = fetch_price(VIX_ID, token, days)
        return [r['date'] for r in rows], [r['close'] for r in rows]
    except Exception:  # noqa
        return None


MKT_DD_KEYS = ('vix20chg', 'ddK', 'riskQ', 'ddVix', 'ddB60')   # 2026-11-06 回測紀錄加大盤欄位：用來模擬「回撤訊號減碼＋選股」


def vix_chg20(vx, ds):
    """VIX 近20個交易日變化（點）"""
    if not vx:
        return None
    i = bisect.bisect_right(vx[0], ds) - 1
    return (vx[1][i] - vx[1][i - 20]) if i >= 20 else None


def mkt_dd_map(token, sc, years):
    """用目前的大盤評分卡，算回測期間每天的回撤訊號（亮幾個、風險模型級別、VIX急升、SPY跌破60日線）
    → {日期: dict(ddK, riskQ, ddVix, ddB60)}；沒有評分卡或抓不到就回傳 {}（百分位用評分卡完整歷史分布）"""
    if not sc or not sc.get('models'):
        return {}
    F, c = mp_features(mp_fetch(token, years))
    cv = np.asarray(c.values, dtype=float)
    out = {}
    for i in range(min(260, len(F) - 1), len(F)):
        try:
            pr = mp_reading(sc, {nm: (F[nm].iloc[i] if nm in F.columns else None) for nm in sc['cols']}, str(F.index[i])[:10],
                            below60=_below60(cv[:i + 1]), below60h=_b60hs(cv[:i + 1]))
            d = (pr or {}).get('dd') or {}
            rk = ((pr or {}).get('models') or {}).get('risk') or {}
            out[str(F.index[i])[:10]] = dict(ddK=d.get('k'), riskQ=rk.get('q'), ddVix=int('VIX急升' in (d.get('on') or [])),
                                             ddB60=int('跌破60日線' in (d.get('on') or [])))
        except Exception:  # noqa
            continue
    return out


def vix_asof(vx, ds):
    if not vx:
        return None
    i = bisect.bisect_right(vx[0], ds) - 1
    return vx[1][i] if i >= 0 else None


def fetch_pt_consensus(sid, token):
    j = fmp_get('/price-target-consensus', dict(symbol=to_fmp_symbol(sid)), token)
    j = j[0] if isinstance(j, list) and j else (j if isinstance(j, dict) else None)
    return j or None


# ── 2026-10-22 美股新增：純價格的風險／時機因子（不多花 API）──
RISK_KEYS = ('max1d20', 'ivol60', 'beta60', 'ret20', 'earnNext', 'secMom')


def risk_feats(b, e, bm):
    """max1d20＝近20日單日最大漲幅%（樂透股效應）；ret20＝近20日漲跌%（一個月反轉）；
    beta60／ivol60＝近60日對大盤（SPY）的 Beta 與扣掉大盤後的特有波動（年化%）"""
    out = dict(max1d20=None, ivol60=None, beta60=None, ret20=None)
    c = b.close
    if e >= 20 and c[e - 20]:
        out['max1d20'] = max((c[k] / c[k - 1] - 1) * 100 for k in range(e - 19, e + 1) if c[k - 1])
        out['ret20'] = (c[e] / c[e - 20] - 1) * 100
    if e >= 60 and bm is not None:
        rs, rm = [], []
        for k in range(e - 59, e + 1):
            i1, i0 = bm.find(b.date[k]), bm.find(b.date[k - 1])
            if i1 > 0 and i0 >= 0 and i1 != i0 and c[k - 1] and bm.close[i0]:
                rs.append(c[k] / c[k - 1] - 1)
                rm.append(bm.close[i1] / bm.close[i0] - 1)
        if len(rs) >= 40:
            rs, rm = np.array(rs), np.array(rm)
            vm = rm.var(ddof=1)
            if vm > 0:
                beta = float(((rs - rs.mean()) * (rm - rm.mean())).sum() / (len(rs) - 1) / vm)
                out['beta60'] = beta
                out['ivol60'] = float((rs - beta * rm).std(ddof=1) * math.sqrt(252) * 100)
    return out


def sector_mom(sb, bm, ds):
    """所屬類股 ETF 近6個月（扣最近1個月）報酬 − 同期 SPY（百分點）"""
    if not sb or bm is None:
        return None
    i = sb.find(ds)
    if i < 126:
        return None
    j, k = i - 21, i - 126
    a, z = bm.find(sb.date[j]), bm.find(sb.date[k])
    if a < 0 or z < 0 or not sb.close[k] or not bm.close[z]:
        return None
    return ((sb.close[j] / sb.close[k] - 1) - (bm.close[a] / bm.close[z] - 1)) * 100


def mid_momentum(b, e, bm):
    """中期動能（扣掉最近1個月，避開短線反轉）：12-1月＝第e-252到e-21根的漲幅、6-1月＝e-126到e-21；
    rs＝扣掉同期間大盤(SPY)漲幅（百分點）"""
    out = dict(rs12_1=None, rs6_1=None)
    for fld, far in (('rs12_1', 252), ('rs6_1', 126)):
        if e < far or not b.close[e - far]:
            continue
        m = b.close[e - 21] / b.close[e - far] - 1
        if bm is None:
            continue
        i1, i0 = bm.find(b.date[e - 21]), bm.find(b.date[e - far])
        if i0 >= 0 and i1 >= 0 and bm.close[i0]:
            out[fld] = (m - (bm.close[i1] / bm.close[i0] - 1)) * 100
    return out


def earnings_label(e):
    """財報日欄位文字：2026-10-28（27天）盤後；今天／明天特別標示"""
    if not e or not e.get('date'):
        return '--'
    try:
        n = (dt.date.fromisoformat(e['date']) - dt.date.today()).days
    except Exception:  # noqa
        return e['date']
    tail = '今天' if n == 0 else ('明天' if n == 1 else f'{n}天')
    return f"{e['date']}（{tail}）" + (e.get('time') or '')


def fetch_profile(sid, token):
    if sid in _profile_cache:
        return _profile_cache[sid]
    try:
        j = fmp_get('/profile', dict(symbol=to_fmp_symbol(sid)), token)
        row = j[0] if isinstance(j, list) and j else {}
    except Exception:  # noqa
        row = {}
    _profile_cache[sid] = row
    return row


# ── 類股分類（FMP sector／industry）：快取在程式同資料夾的 JSON，同一檔只查一次；全美股清單載入時順便填入（不多花 API）──
SECTOR_ZH = {'Technology': '科技', 'Healthcare': '醫療保健', 'Financial Services': '金融', 'Consumer Cyclical': '非必需消費',
             'Consumer Defensive': '必需消費', 'Industrials': '工業', 'Energy': '能源', 'Basic Materials': '原物料',
             'Utilities': '公用事業', 'Real Estate': '不動產', 'Communication Services': '通訊服務'}
IND_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'industry_cache_us.json')
_ind_cache = None


def _ind_load():
    global _ind_cache
    if _ind_cache is None:
        try:
            with open(IND_FILE, 'r', encoding='utf-8') as f:
                _ind_cache = json.load(f)
        except Exception:  # noqa
            _ind_cache = {}
    return _ind_cache


def ind_save():
    try:
        with open(IND_FILE, 'w', encoding='utf-8') as f:
            json.dump(_ind_load(), f, ensure_ascii=False)
    except Exception:  # noqa
        pass


def ind_put(sid, sector, industry):
    if sector or industry:
        _ind_load()[sid] = [sector or '', industry or '']


def ind_label(sid):
    v = _ind_load().get(sid)
    if not v:
        return ''
    sec, ind = v
    return f"{SECTOR_ZH.get(sec, sec)}｜{ind}" if ind else SECTOR_ZH.get(sec, sec)


def get_industry(sid, token):
    """類股分類文字（例：科技｜Semiconductors）；快取沒有才查 /profile（每檔一次）"""
    if sid not in _ind_load():
        p = fetch_profile(sid, token)
        ind_put(sid, p.get('sector'), p.get('industry'))
    return ind_label(sid)


def fetch_name(sid, token, names=None):
    if names and sid in names:
        return names[sid]
    return fetch_profile(sid, token).get('companyName') or sid


def get_sector_benchmark(token, days, sector):
    etf = SECTOR_ETF_MAP.get(sector or '')
    if not etf:
        return None
    key = (etf, days)
    if key not in _sector_bm_cache:
        try:
            _sector_bm_cache[key] = fetch_benchmark(token, days, etf)
        except Exception:  # noqa
            _sector_bm_cache[key] = None
    return _sector_bm_cache[key]


def reset_sector_cache():
    _sector_bm_cache.clear()


def fetch_pe_range(sid, token, years=3):
    """近3年 P/E 區間（/ratios 年頻；季頻在基本方案會回 402）"""
    j = fmp_get('/ratios', dict(symbol=to_fmp_symbol(sid), period='annual', limit=years + 1), token)
    if not isinstance(j, list) or not j:
        raise RuntimeError('回傳空陣列（可能此方案未開通 /ratios）')
    j = sorted(j, key=lambda r: str(r.get('date')))
    vals = []
    for r in j:
        v = r.get('priceToEarningsRatio', r.get('priceEarningsRatio', r.get('peRatio')))
        try:
            v = float(v)
        except Exception:  # noqa
            continue
        if math.isfinite(v) and v > 0:
            vals.append(v)
    if not vals:
        raise RuntimeError('解析不出P/E欄位')
    return dict(min=min(vals), max=max(vals), current=vals[-1])


def _q_of(datestr):
    y, mo = int(datestr[:4]), int(datestr[5:7])
    return y, (mo - 1) // 3 + 1


def _prev_q(y, q):
    return (y - 1, 4) if q == 1 else (y, q - 1)


def fetch_revenue_yoy_qoq(sid, token):
    """近3季營收 YoY／QoQ（/income-statement 季報；季度以財報期末日推算日曆季）"""
    j = fmp_get('/income-statement', dict(symbol=to_fmp_symbol(sid), period='quarter', limit=20), token)
    if not isinstance(j, list) or not j:
        return None
    items = []
    for r in j:
        if r.get('revenue') is None:
            continue
        d = str(r['date'])[:10]
        y, q = _q_of(d)
        items.append((d, y, q, float(r['revenue'])))
    if not items:
        return None
    items.sort()
    mp = {(y, q): v for _, y, q, v in items}
    out = []
    for _, y, q, v in items[-3:]:
        pv = mp.get(_prev_q(y, q))
        ly = mp.get((y - 1, q))
        out.append(dict(year=y, quarter=q, revenue=v, qoq=(v - pv) / pv * 100 if pv else None,
                        yoy=(v - ly) / ly * 100 if ly else None))
    return out


def last_n_calendar_quarters(n):
    t = dt.date.today()
    y, q = t.year, (t.month - 1) // 3 + 1
    out = []
    for _ in range(n):
        out.insert(0, dict(year=y, quarter=q))
        y, q = _prev_q(y, q)
    return out


def fetch_quarterly_avg_price_yoy(sid, token, quarters=None):
    quarters = quarters or last_n_calendar_quarters(3)
    rows = fetch_price(sid, token, start=dt.date(quarters[0]['year'] - 1, 1, 1))
    sums, cnts = {}, {}
    for r in rows:
        k = _q_of(r['date'])
        if r['close'] > 0:
            sums[k] = sums.get(k, 0) + r['close']
            cnts[k] = cnts.get(k, 0) + 1
    avg = {k: sums[k] / cnts[k] for k in sums}
    out = []
    for qq in quarters:
        ta, la = avg.get((qq['year'], qq['quarter'])), avg.get((qq['year'] - 1, qq['quarter']))
        out.append(dict(year=qq['year'], quarter=qq['quarter'], avg=ta, avgLastYear=la,
                        yoy=(ta - la) / la * 100 if (ta is not None and la) else None))
    return out


def fetch_quote(sid, token):
    try:
        j = fmp_get('/quote', dict(symbol=to_fmp_symbol(sid)), token)
        return j[0] if isinstance(j, list) and j else None
    except Exception:  # noqa
        return None


# ── 盤中即時量換算成全天估計量（2026-10-19）：盤中的累積成交量只是「到目前為止」的量，直接拿來跟均量比，
#    幾乎每檔都會被誤判成「地量」。依開盤後經過的時間推估全天量；成交量前段較多，累積比例 ≈ 時間比例^0.8；
#    開盤15分鐘內以15分鐘計（避免放大太多），收盤後（或開盤前）不換算。
def intraday_volume_factor(ts_utc, tz, open_min, close_min):
    try:
        from zoneinfo import ZoneInfo
        loc = ts_utc.astimezone(ZoneInfo(tz))
        t = loc.hour * 60 + loc.minute
        if t >= close_min or t <= open_min:
            return 1.0
        frac = max((t - open_min) / (close_min - open_min), 15 / (close_min - open_min))
        return 1.0 / frac ** 0.8
    except Exception:  # noqa
        return 1.0


def merge_realtime_quote(rows, q):
    """把 /quote 的最新報價合成一根今天的K棒（日期由 timestamp 換算，收盤前後可能有日期邊界誤差）"""
    if not q or q.get('timestamp') is None or q.get('price') is None:
        return rows, False
    try:
        today = dt.datetime.utcfromtimestamp(float(q['timestamp'])).date().isoformat()
        c = float(q['price'])
    except Exception:  # noqa
        return rows, False
    if (rows and today <= rows[-1]['date']) or not c or not math.isfinite(c):
        return rows, False

    def g(k):
        try:
            v = float(q.get(k))
            return v if (math.isfinite(v) and v) else c
        except Exception:  # noqa
            return c
    try:
        vol = float(q.get('volume') or 0)
    except Exception:  # noqa
        vol = 0
    # 盤中累積量 → 全天估計量（美股 09:30～16:00 美東時間）
    if vol and math.isfinite(vol):
        vol = round(vol * intraday_volume_factor(dt.datetime.fromtimestamp(float(q['timestamp']), dt.timezone.utc),
                                                 'America/New_York', 570, 960))
    return rows + [dict(date=today, open=g('open'), high=g('dayHigh'), low=g('dayLow'), close=c,
                        volume=vol if math.isfinite(vol) else 0)], True


UNIVERSE_MIN_PRICE = 10.0        # 全美股股票池：股價 ≥10 美元
UNIVERSE_MIN_DOLLAR_VOL = 1e7     # 成交金額（股價×成交量）≥1000 萬美元
UNIVERSE_MAX = 2000               # 依成交金額由大到小取前 2000 檔
ALL2000_LABEL = '全美股2000'       # 同 fetch_market_universe（約2000檔）
# 全美股2000 一次跑完記憶體不夠（Streamlit Cloud）→ 拆成兩個清單：依成交金額排名交錯分配（第1、3、5…名／第2、4、6…名），
# 兩份的大中小型股比例相同，各自都能代表全市場（大盤溫度計也能各自計算）
ALL2000_PARTS = {'全美股2000-A': 0, '全美股2000-B': 1}


def all2000_part(ids, part):
    return list(ids)[part::2]


def filter_universe_rows(rows, min_price=UNIVERSE_MIN_PRICE, min_dv=UNIVERSE_MIN_DOLLAR_VOL, cap=UNIVERSE_MAX):
    """company-screener 結果 → 排除股價 <10、成交金額 <1000萬美元，依成交金額排序取前 cap 檔"""
    out = []
    for r in rows or []:
        sym = r.get('symbol')
        if not sym:
            continue
        try:
            px = float(r.get('price') or 0)
        except Exception:  # noqa
            px = 0.0
        try:
            vol = float(r.get('volume') or 0)
        except Exception:  # noqa
            vol = 0.0
        if px and px < min_price:
            continue
        dv = px * vol
        if px and vol and dv < min_dv:
            continue
        out.append((dv, sym, r.get('companyName') or sym))
        ind_put(sym, r.get('sector'), r.get('industry'))   # 順便記下類股分類
    out.sort(key=lambda x: -x[0])
    return [dict(id=sym, name=nm) for _, sym, nm in out[:cap]]


def fetch_market_universe(token):
    # volumeMoreThan 只是粗篩（高價股成交股數少也可能成交金額很大），真正門檻用 股價×成交量 ≥1000萬美元
    j = fmp_get('/company-screener', dict(exchange='NYSE,NASDAQ', country='US', isEtf='false', isFund='false',
                                          isActivelyTrading='true', priceMoreThan=int(UNIVERSE_MIN_PRICE),
                                          volumeMoreThan=5000, limit=6000), token, timeout=60)
    if not isinstance(j, list) or not j:
        raise RuntimeError('company-screener 回傳空清單，請確認 API Key 是否有效')
    out = filter_universe_rows(j)
    ind_save()
    if not out:
        raise RuntimeError('company-screener 篩選後沒有股票（股價≥10、成交金額≥1000萬美元）')
    return out


def fetch_market_snapshot(token, progress=None):
    """全市場（NYSE+NASDAQ，約2000檔）逐檔查 /quote，平行查詢＋限流；回傳 [{id,name,pct,volume}]"""
    uni = fetch_market_universe(token)
    names = {u['id']: u['name'] for u in uni}
    out, done = [], [0]
    lock = threading.Lock()

    def one(u):
        q = fetch_quote(u['id'], token)
        with lock:
            done[0] += 1
            if progress:
                progress(done[0], len(uni))
        if not q:
            return None
        pct = q.get('changesPercentage', q.get('changePercentage'))
        try:
            pct = float(pct)
        except Exception:  # noqa
            pct = None
        try:
            vol = float(q.get('volume'))
        except Exception:  # noqa
            vol = None
        return dict(id=u['id'], name=names.get(u['id']) or q.get('name') or u['id'], pct=pct, volume=vol)
    with ThreadPoolExecutor(MARKET_SCAN_CONCURRENCY) as ex:
        for r in ex.map(one, uni):
            if r:
                out.append(r)
    if not out:
        raise RuntimeError('未取得任何報價資料，請確認 API Key 是否有效')
    return out, len(uni)


# ── 分析師評等／目標價／內部人交易（美股專屬；FMP 不提供空單比例）──
def fetch_analyst_bundle(sid, token):
    sym = to_fmp_symbol(sid)
    out, errs = {}, []
    for key, path, params, first in [
        ('consensus', '/grades-consensus', {}, True), ('grades', '/grades', {}, False),
        ('pt_consensus', '/price-target-consensus', {}, True), ('pt_summary', '/price-target-summary', {}, True),
        ('insider', '/insider-trading/search', dict(page=0, limit=20), False)]:
        try:
            j = fmp_get(path, dict(symbol=sym, **params), token)
            j = j if isinstance(j, list) else []
            out[key] = (j[0] if j else None) if first else j
        except Exception as ex:  # noqa
            out[key] = None if first else []
            errs.append(f'{key}：{ex}')
    out['errs'] = errs
    return out


# ── 回測用：季營收（當時已公告判斷用季末+45天估計）──
def fetch_revenue_hist_us(sid, token, quarters_back):
    j = fmp_get('/income-statement', dict(symbol=to_fmp_symbol(sid), period='quarter',
                                          limit=min(40, quarters_back + 4)), token)
    mp = {}
    for r in j if isinstance(j, list) else []:
        if r.get('revenue') is None:
            continue
        mp[_q_of(str(r['date'])[:10])] = float(r['revenue'])
    return mp


def quarter_end(y, q):
    m = q * 3
    nxt = dt.date(y + (m == 12), m % 12 + 1, 1)
    return nxt - dt.timedelta(days=1)


def revenue_known_by_us(y, q, asof):
    return dt.date.fromisoformat(asof) >= quarter_end(y, q) + dt.timedelta(days=45)


def last_n_known_quarters_us(asof, n):
    d = dt.date.fromisoformat(asof)
    y, q = d.year, (d.month - 1) // 3 + 1
    out = []
    for _ in range(8):
        if revenue_known_by_us(y, q, asof):
            out.append((y, q))
            if len(out) >= n:
                break
        y, q = _prev_q(y, q)
    return out[::-1]


def price_quarter_avg_map(b: Bars):
    sums, cnts = {}, {}
    for d, c in zip(b.date, b.close):
        k = _q_of(d)
        sums[k] = sums.get(k, 0) + c
        cnts[k] = cnts.get(k, 0) + 1
    return {k: sums[k] / cnts[k] for k in sums}


def divergence_asof_us(rev, pxq, asof):
    """評估日當下可見的最近1季：營收YoY − 均價YoY（divTotal）與單獨的均價YoY（priceYoy1q）"""
    qs = last_n_known_quarters_us(asof, 1)
    if not qs:
        return None, None
    y, q = qs[0]
    rt, rl = rev.get((y, q)), rev.get((y - 1, q))
    pt_, pl = pxq.get((y, q)), pxq.get((y - 1, q))
    pyoy = (pt_ - pl) / pl * 100 if (pl and pt_ is not None) else None
    div = None
    if rl and rt is not None and pyoy is not None:
        div = (rt - rl) / rl * 100 - pyoy
    return div, pyoy


# ════════════════════════════════════════════════════════════════════
#  歷史回測
# ════════════════════════════════════════════════════════════════════
# ── 回測記憶體：每檔結果轉成「欄位→numpy 陣列」，最後逐欄合併（合併完一欄就釋放該欄），
# 記憶體高峰約只有最終資料的 1 倍，不會像 pd.concat＋排序＋複製那樣疊到 3 倍 ──
DEAD_BT_COLS = ('crossMa60_3', 'crossMa100_3', 'gcBelow0_3', '_ckMeta')   # 已確認無效、旗標已移除的欄位，不再存進回測紀錄


def frame_arrays(d):
    return {c: d[c].to_numpy(copy=True) for c in d.columns if c not in DEAD_BT_COLS}


def low_mem_concat(frames, sort=True):
    """frames：list of {欄位: 陣列}；依 evalDate、stockId 排序後組成 DataFrame（數值欄一律 float32）"""
    frames = [f for f in frames if f and len(next(iter(f.values()))) > 0]
    if not frames:
        return pd.DataFrame()
    cols = []
    seen = set()
    for f in frames:
        for c in f:
            if c not in seen:
                seen.add(c)
                cols.append(c)
    front = [c for c in ('evalDate', 'stockId', 'name', 'sector') if c in seen]
    cols = front + [c for c in cols if c not in front]
    order = None
    if sort and 'evalDate' in seen and 'stockId' in seen:
        ed = np.concatenate([np.asarray(f['evalDate']).astype(str) for f in frames])
        sid = np.concatenate([np.asarray(f['stockId']).astype(str) for f in frames])
        order = np.lexsort((sid, ed))
        del ed, sid
    lens = [len(next(iter(f.values()))) for f in frames]
    out = {}
    for c in cols:
        parts = []
        for f, n in zip(frames, lens):
            v = f.pop(c, None)
            if v is None:
                v = np.full(n, np.nan, dtype=np.float32) if c not in front else np.array([''] * n, dtype=object)
            parts.append(v)
        arr = np.concatenate(parts)
        del parts
        if order is not None:
            arr = arr[order]
        if c not in front:
            arr = pd.to_numeric(pd.Series(arr), errors='coerce').to_numpy(dtype=np.float32)
        out[c] = arr
    frames.clear()
    return pd.DataFrame(out, copy=False)


def add_derived(df, inplace=False):
    if df.attrs.get('derived'):
        return df
    if not inplace:
        df = df.copy()

    def b01(s, cond):
        return np.where(s.isna(), np.nan, cond.astype(float))
    if 'relStrength20' in df:
        df['relStrengthPositive'] = b01(df['relStrength20'], df['relStrength20'] > 0)
    if 'volRatio' in df:
        df['volSurge15'] = b01(df['volRatio'], df['volRatio'] >= 1.5)
        df['volSurge2'] = b01(df['volRatio'], df['volRatio'] >= 2)
        df['volLow05'] = b01(df['volRatio'], df['volRatio'] <= 0.5)
    if 'volRangePos' in df:
        df['volRangeHigh90'] = b01(df['volRangePos'], df['volRangePos'] >= 90)
        df['volRangeLow10'] = b01(df['volRangePos'], df['volRangePos'] <= 10)
    return df



def store_bt_df(df):
    """回測資料存進 session 前先整理一次：衍生欄位只算一次、數值轉 float32、代號／名稱轉 category，
    全美股約20萬筆時可省下大半記憶體（Streamlit Cloud 記憶體上限約 1GB，超過會整個 App 當掉）"""
    if df is None or not len(df):
        return df
    df = add_derived(df, inplace=True)   # 剛跑完／剛載入的資料不再複製一份，省一倍記憶體高峰
    for c in [c for c in DEAD_BT_COLS if c in df.columns]:
        del df[c]
    for c in df.columns:
        if c in ('evalDate', 'stockId', 'name'):
            continue
        if (pd.api.types.is_float_dtype(df[c]) or pd.api.types.is_integer_dtype(df[c])) and df[c].dtype != np.float32:
            df[c] = df[c].astype(np.float32)
    for c in ('stockId', 'name', 'sector'):
        if c in df.columns and not isinstance(df[c].dtype, pd.CategoricalDtype):
            df[c] = df[c].fillna('').astype(str).astype('category')
    df['evalDate'] = df['evalDate'].astype(str)
    df.attrs['derived'] = True
    return df


def release_bt_state(ss):
    """清掉上一份回測資料與衍生的快取／壓縮檔，釋放記憶體"""
    import gc
    for k in ('bt_df', '_bt_memo', '_bt_csv', '_bt_csv_sig', 'live_stats', 'live_stats_sig'):
        ss.pop(k, None)
    gc.collect()


def bt_memo_ready(ss, name, params):
    """這組參數是否已經算過（不觸發計算）"""
    df = ss.get('bt_df')
    sig = (ss.get('bt_ver'), id(df), len(df) if df is not None else 0)
    memo = ss.get('_bt_memo')
    return bool(memo) and memo.get('_sig') == sig and ((name,) + tuple(params)) in memo


def bt_memo(ss, name, params, fn):
    """回測分析結果快取（存在 session）：同一份回測資料、同樣參數只算一次，
    改任何一個選單時 Streamlit 會整頁重跑，沒有快取的話每次都要重算幾十秒。"""
    df = ss.get('bt_df')
    sig = (ss.get('bt_ver'), id(df), len(df) if df is not None else 0)
    memo = ss.get('_bt_memo')
    if memo is None or memo.get('_sig') != sig:
        memo = {'_sig': sig}
        ss['_bt_memo'] = memo
    key = (name,) + tuple(params)
    if key not in memo:
        memo[key] = fn()
    return memo[key]


def bt_csv_gz(df):
    import gzip
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode='wb', compresslevel=5) as gz:
        with io.TextIOWrapper(gz, encoding='utf-8-sig', newline='') as tw:
            df.to_csv(tw, index=False, float_format='%.9g')   # float32 需要9位有效數字才能原值還原
    return buf.getvalue()


BT_CKPT_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bt_ckpt_us.csv.gz')   # 2026-11-20 回測每跑1/3自動存進度（伺服器端；App 沒重開時可還原）
BT_CK_PARTS = 3


def bt_ck_bytes(frames, meta):
    """2026-11-20 回測進度檔（跟台股版同一套）：目前為止的原始紀錄（.csv.gz），第一列附 _ckMeta（段別、股票池、選項、已完成的代號），
    上傳即可接續；美股回測是多執行緒、完成順序不固定，所以記錄「已完成哪些代號」而不是跑到第幾檔。這個檔也能直接拿去「載入」分析"""
    d = low_mem_concat([dict(f) for f in frames], sort=False)   # low_mem_concat 會清空傳入的 frames，要給複本
    if not len(d):
        return None
    d['_ckMeta'] = None
    d.loc[0, '_ckMeta'] = json.dumps(meta, ensure_ascii=False)
    out = bt_csv_gz(d)
    del d
    gc.collect()
    return out


def bt_ck_save(data, meta):
    try:
        with open(BT_CKPT_FILE, 'wb') as fh:
            fh.write(data)
        with open(BT_CKPT_FILE + '.meta', 'w', encoding='utf-8') as fh:
            json.dump({k: v for k, v in dict(meta, time=dt.datetime.now().strftime('%m/%d %H:%M')).items() if k not in ('ids', 'names', 'done_ids')},
                      fh, ensure_ascii=False)
    except Exception:  # noqa
        pass


def bt_ck_meta():
    try:
        with open(BT_CKPT_FILE + '.meta', 'r', encoding='utf-8') as fh:
            return json.load(fh)
    except Exception:  # noqa
        return None


def bt_ck_clear():
    for p_ in (BT_CKPT_FILE, BT_CKPT_FILE + '.meta'):
        try:
            os.remove(p_)
        except Exception:  # noqa
            pass


def bt_ck_load(f):
    """讀回測進度檔 → (已完成的原始紀錄 DataFrame, meta)"""
    if hasattr(f, 'seek'):
        f.seek(0)
    d = pd.read_csv(f, compression='gzip', dtype={'stockId': str}, low_memory=False)
    meta = None
    if '_ckMeta' in d.columns:
        v = d['_ckMeta'].dropna()
        meta = json.loads(v.iloc[0]) if len(v) else None
        del d['_ckMeta']
    if not meta:
        raise ValueError('這個檔不是回測進度檔（沒有進度資訊）；完整的回測原始紀錄請用下方「載入」')
    for c in d.columns:
        if c not in ('evalDate', 'stockId', 'name') and (pd.api.types.is_float_dtype(d[c]) or pd.api.types.is_integer_dtype(d[c])):
            d[c] = d[c].astype(np.float32)
    d['evalDate'] = d['evalDate'].astype(str)
    return d, meta


def merge_dup_rows(df):
    """2026-11-08 同日同檔出現多次（分開勾選選項跑同一段，或段與段交界）→ 合併成一列：每個欄位取最後一個非空值。
    例如同一段先跑「財報品質＋三大法人」、再只勾「月營收」跑一次，兩個檔一起載入就會合併成完整欄位"""
    if not len(df):
        return df
    m = df.duplicated(['evalDate', 'stockId'], keep=False).to_numpy()
    if not m.any():
        return df
    merged = df[m].groupby(['evalDate', 'stockId'], sort=False).last().reset_index()[list(df.columns)]
    out = pd.concat([df[~m], merged], ignore_index=True)
    return out.sort_values(['evalDate', 'stockId']).reset_index(drop=True)


def load_bt_files(files):
    """一次載入一個或多個回測原始紀錄檔（例如三年分六段各一個），逐檔轉成欄位陣列後低記憶體合併，再去除重複（同日同檔）"""
    parts = []
    for f in files:
        if hasattr(f, 'seek'):
            f.seek(0)
        d = pd.read_csv(f, compression='gzip' if f.name.endswith('.gz') else None, dtype={'stockId': str})
        for c in d.columns:   # 先逐檔轉 float32，合併時記憶體高峰較低
            if c not in ('evalDate', 'stockId', 'name') and (pd.api.types.is_float_dtype(d[c]) or pd.api.types.is_integer_dtype(d[c])):
                d[c] = d[c].astype(np.float32)
        d['evalDate'] = d['evalDate'].astype(str)
        parts.append(frame_arrays(d))
        del d
        __import__("gc").collect()
    df = low_mem_concat(parts, sort=len(parts) > 1)
    del parts
    if len(files) > 1 and len(df):
        df = merge_dup_rows(df)   # 2026-11-08 重複列合併欄位（段與段交界，或分開勾選選項跑同一段再一起載入）
    return store_bt_df(df)


BT_SEG_MONTHS = 6   # 三年分六段：每段半年（全美股一年一段容易超過 Streamlit Cloud 記憶體）
BT_SEG_OPTIONS = (['自訂月數'] + [f'三年分六段・第{i + 1}段（{i * 6}～{i * 6 + 6}個月前）' for i in range(6)]
                  # 2026-11-06 加測 2022 空頭：第7～10段＝3～5年前（約 2021-11～2023-11；S&P 500 2022 年約 −19%、那斯達克約 −33%）
                  + [f'加測2022空頭・第{i + 1}段（{i * 6}～{i * 6 + 6}個月前）' for i in range(6, 10)]
                  # 2026-11-06 加測 2020 疫情崩盤＋V 型反彈：第11～14段＝5～7年前（約 2019-11～2021-11）
                  + [f'加測2020崩盤・第{i + 1}段（{i * 6}～{i * 6 + 6}個月前）' for i in range(10, 14)]
                  # 2026-11-12 十年回測：第15～20段＝7～10年前（約 2016-11～2019-11，含 2018 Q4 急跌）
                  + [f'十年回測・第{i + 1}段（{i * 6}～{i * 6 + 6}個月前）' for i in range(14, 20)]
                  # 2026-12-01 長期驗證：第21～38段＝10～19年前（約 2008-03～2017-01；含 2008 金融海嘯、2009 動能崩盤、2011 歐債、2015-16 油價崩跌）
                  #   只拿來驗證、不拿來調參數；一定要勾「含下市股」（2008 前後倒閉、併購的股票很多）
                  + [f'長期驗證・第{i + 1}段（{i * 6}～{i * 6 + 6}個月前）' for i in range(20, 38)])

WINSOR_OPTIONS = {'截尾 1%／99%（建議）': 0.01, '截尾 0.5%／99.5%': 0.005, '不處理': 0.0}
ANALYSIS_DEFAULTS = dict(min_px=10.0, wq=0.01)


def prep_analysis_df(df, min_px=10.0, wq=0.01):
    """全美股資料含大量小型股：先濾掉低價股，再把 5/10/20 日報酬截尾（winsorize），
    避免少數暴漲暴跌（雞蛋水餃股、反向分割資料錯誤）把平均報酬／t值拉歪。
    回傳 (截尾後df, 未截尾df［飆股搜尋用］, {h: (下限, 上限)}, 被濾掉的筆數)"""
    n0 = len(df)
    if min_px and min_px > 0 and 'entryClose' in df.columns:
        df = df[df['entryClose'] >= min_px]
    raw = df
    cuts = {}
    if wq and wq > 0 and len(df):
        new = {}
        for h in HORIZONS:
            c = f'ret{h}d'
            if c in df.columns and df[c].notna().any():
                lo, hi = df[c].quantile([wq, 1 - wq])
                new[c] = df[c].clip(lo, hi)
                cuts[h] = (float(lo), float(hi))
        df = df.assign(**new)   # 只換報酬欄，其他欄位共用（Copy-on-Write），不整張表複製
    return df, raw, cuts, n0 - len(raw)


EXIT_KEYS = ('mdd20', 'mfu20', 'ret60d', 'xStop8', 'xTp20', 'xSt8Tp20', 'xTrail10', 'xTp30', 'xSt15Tp30', 'xSt15Tp30d')   # 2026-12-06 加飆股 +30%／−15%


def exit_feats(b, e):
    """2026-11-03 出場規則回測：進場（評估日收盤）後的路徑。全部是 % 報酬：
    mdd20／mfu20＝20日內最低價／最高價相對進場價；ret60d＝持有60日；
    xStop8＝20日內跌破 −8% 就停損（以 −8% 計），否則抱滿20日；xTp20＝20日內漲到 +20% 就停利，否則抱滿20日；
    xSt8Tp20＝兩者都設（同一天都碰到時保守當作先停損）；xTrail10＝收盤自進場後最高收盤回落10%就出場，否則抱滿20日"""
    out = dict.fromkeys(EXIT_KEYS)
    ec = b.close[e]
    if not ec or e + 20 >= b.n:
        return out
    lo = [b.low[j] / ec - 1 for j in range(e + 1, e + 21)]
    hi = [b.high[j] / ec - 1 for j in range(e + 1, e + 21)]
    r20 = b.close[e + 20] / ec - 1
    out['mdd20'], out['mfu20'] = min(lo) * 100, max(hi) * 100
    if e + 60 < b.n:
        out['ret60d'] = (b.close[e + 60] / ec - 1) * 100
    ds = next((k for k, v in enumerate(lo) if v <= -0.08), None)
    dt_ = next((k for k, v in enumerate(hi) if v >= 0.20), None)
    out['xStop8'] = -8.0 if ds is not None else r20 * 100
    out['xTp20'] = 20.0 if dt_ is not None else r20 * 100
    if ds is None and dt_ is None:
        out['xSt8Tp20'] = r20 * 100
    elif dt_ is None or (ds is not None and ds <= dt_):
        out['xSt8Tp20'] = -8.0
    else:
        out['xSt8Tp20'] = 20.0
    pk, x = ec, None
    for j in range(e + 1, e + 21):
        c = b.close[j]
        pk = max(pk, c)
        if c <= pk * 0.9:
            x = c / ec - 1
            break
    out['xTrail10'] = (x if x is not None else r20) * 100
    # 2026-12-06 飆股出場：xTp30＝20日內碰 +30% 就停利；xSt15Tp30＝+30% 停利／−15% 停損，依「哪天先碰到」判斷
    #   同一天兩邊都碰到時保守當作先停損；跳空開低在 −15% 以下時用開盤價（較真實）；xSt15Tp30d＝出場的第幾個交易日（沒出場＝20）
    op = [b.open[j] / ec - 1 for j in range(e + 1, e + 21)]
    d30 = next((k for k, v in enumerate(hi) if v >= 0.30), None)
    out['xTp30'] = 30.0 if d30 is not None else r20 * 100
    d15 = next((k for k, v in enumerate(lo) if v <= -0.15), None)
    if d15 is None and d30 is None:
        out['xSt15Tp30'], out['xSt15Tp30d'] = r20 * 100, 20
    elif d30 is None or (d15 is not None and d15 <= d30):
        out['xSt15Tp30'], out['xSt15Tp30d'] = min(-15.0, op[d15] * 100), d15 + 1
    else:
        out['xSt15Tp30'], out['xSt15Tp30d'] = max(30.0, op[d30] * 100), d30 + 1
    return out


def run_backtest(token, universe, months_back, include_div, include_sector, min_liq, vp_params,
                 delay=0.0, on_progress=None, should_stop=None, names=None, workers=8, min_px=0.0,
                 stock_timeout=150, stall_timeout=300, end_offset_months=0, include_earn=True, include_pt=False, include_ev=False,
                 include_fq=False, skip_ids=None, prior=None, on_part=None, parts=BT_CK_PARTS, include_mcap=False):
    """2026-11-20 接續：skip_ids＝進度檔裡已完成的代號（略過不抓）、prior＝已完成的紀錄；on_part 每完成 1/parts 呼叫一次（存進度）。
    回測：多執行緒平行抓資料（所有請求共用限流器），每檔算完就轉成 DataFrame 以節省記憶體。
    universe 可以是全美股約2000檔（fetch_market_universe），時間主要花在 API：2000檔約需 8～10 分鐘。"""
    buf = 60
    maxh = max(HORIZONS)
    off = int(end_offset_months or 0)   # 分段回測：評估區間往前推 off 個月（例：第2段＝1～2年前）
    price_days = (months_back + off) * 30 + buf + maxh + 10 + (1100 if include_fq else 400)   # +400天：52週高點、布林收窄需要約一年歷史；P/E 近3年位階要 +1100 天
    q_back = math.ceil((months_back + off) / 3) + 5
    # 2026-12-01 第21段以後（10年前以上）：個股股價只抓到「評估區間結束＋未來報酬所需天數」，資料量和記憶體約減半
    #   （這樣最後一筆會早於今天 → 走下市股的分支：起點用今天往回推、評估到最後一筆，區間計算不變）
    _bt_end = (dt.date.today() - dt.timedelta(days=off * 30) + dt.timedelta(days=int(maxh * 1.6) + 30)) if off >= 120 else None
    bm_err = None
    try:
        bm = fetch_benchmark(token, price_days)
        vx = fetch_vix(token, price_days)   # VIX：整次回測抓一次（抓不到就不出現 VIX 條件）
    except Exception as ex:  # noqa
        bm, bm_err = None, str(ex)
    if include_sector:
        reset_sector_cache()
    names = names or {}
    total = len(universe)
    vx = locals().get('vx')
    try:   # 2026-11-06 回撤訊號（需要先建立大盤評分卡；每次回測多抓約5次API）
        ddm = mkt_dd_map(token, mp_load(), (months_back + off) / 12 + 2.2)
    except Exception:  # noqa
        ddm = {}
    ev_state = {k: {'ok': 0, 'fail': 0, 'err': None, 'off': False} for k in ('shares', 'grades', 'insider')}
    fq_state = {'ok': 0, 'fail': 0, 'err': None, 'off': False}   # 財報品質／P/E：前20檔全部失敗（方案不支援季報）就停止抓
    pt_state = {'ok': 0, 'fail': 0, 'err': None, 'off': False}   # 前20檔目標價全部失敗（方案不支援）→ 之後不再抓，省API
    pt_lock = threading.Lock()

    def one(sid):
        """回傳 (DataFrame 或 None, 失敗訊息或 None)"""
        try:
            rows = fetch_price(sid, token, price_days, end=_bt_end)
            b = Bars(rows)
            n = b.n
            # 評估區間起點用「實際抓到的最新一天」往回推（FMP 資料有時不是到今天）
            # 2026-11-20 修正：已下市股票（最後一筆早於今天超過10天）改用今天往回推，否則評估區間會跟著下市日往前錯位；
            #   而且一路評估到最後一筆（未來報酬欄位留空），回測才看得到下市前的崩跌
            _last = dt.date.fromisoformat(b.date[-1])
            _dead = (dt.date.today() - _last).days > 10
            _ref = dt.date.today() if _dead else _last
            ev_end = n if _dead else n - maxh
            if n - maxh <= buf and not (_dead and n > buf):
                return None, f'資料天數不夠（僅{n}筆，需要至少{buf + maxh + 1}筆）'
            win_start = _ds(_ref - dt.timedelta(days=(months_back + off) * 30))
            win_end = _ds(_ref - dt.timedelta(days=off * 30)) if off else None
            if _dead and b.date[-1] < win_start:
                return None, f'已在評估區間前下市（最後交易日 {b.date[-1]}）'
            rev, pxq = {}, {}
            if include_div:
                try:
                    rev = fetch_revenue_hist_us(sid, token, q_back)
                    pxq = price_quarter_avg_map(b)
                except Exception:  # noqa
                    rev = {}
            sector_bm = None
            if include_sector:
                try:
                    sector_bm = get_sector_benchmark(token, price_days, fetch_profile(sid, token).get('sector'))
                except Exception:  # noqa
                    sector_bm = None
            ehist = None
            if include_earn:
                try:   # 財報歷史（每季一筆，抓約6年份就夠三段回測用）
                    ehist = fetch_earnings_hist(sid, token, limit=math.ceil((months_back + off) / 3) + 12)
                except Exception:  # noqa
                    ehist = []
            pth = None
            if include_pt and not pt_state['off']:
                try:   # 目標價：抓到評估區間起點再往前 400 天（比對同一機構上一次目標價用）
                    pth = fetch_pt_hist(sid, token, _ds(dt.date.fromisoformat(win_start) - dt.timedelta(days=400)))
                    with pt_lock:
                        pt_state['ok'] += 1
                except Exception as ex_:  # noqa
                    pth = None
                    with pt_lock:
                        pt_state['fail'] += 1
                        pt_state['err'] = str(ex_)[:150]
                        if pt_state['ok'] == 0 and pt_state['fail'] >= 20:
                            pt_state['off'] = True
            evh = {}
            if include_ev:   # 評等升降／內部人買進／流通股數：各自前20檔全部失敗（方案不支援）就停止抓
                since_ev = _ds(dt.date.fromisoformat(win_start) - dt.timedelta(days=430))
                for k_, fn_ in (('shares', lambda: fetch_shares_hist(sid, token, limit=math.ceil((months_back + off) / 3) + 10)),
                                ('grades', lambda: fetch_grades_hist(sid, token)),
                                ('insider', lambda: fetch_insider_hist(sid, token, since_ev))):
                    stt_ = ev_state[k_]
                    if stt_['off']:
                        continue
                    try:
                        evh[k_] = fn_()
                        with pt_lock:
                            stt_['ok'] += 1
                    except Exception as ex_:  # noqa
                        with pt_lock:
                            stt_['fail'] += 1
                            stt_['err'] = str(ex_)[:150]
                            if stt_['ok'] == 0 and stt_['fail'] >= 20:
                                stt_['off'] = True
            fqf = None
            if include_fq and not fq_state['off']:
                try:
                    _, fqf = fin_feats_series(b, fetch_fin_hist(sid, token, limit=math.ceil((months_back + off) / 3) + 20))
                    with pt_lock:
                        fq_state['ok'] += 1
                except Exception as ex_:  # noqa
                    with pt_lock:
                        fq_state['fail'] += 1
                        fq_state['err'] = str(ex_)[:150]
                        if fq_state['ok'] == 0 and fq_state['fail'] >= 20:
                            fq_state['off'] = True
            raw = None   # 2026-12-02 長期段落（10年前以上）：最低股價／成交金額門檻改用未還原分割的真實股價
            if off >= 120 and (min_px > 0 or min_liq > 0):
                try:
                    raw = fetch_price_raw_map(sid, token, dt.date.fromisoformat(b.date[0]), dt.date.fromisoformat(b.date[-1])) or None
                except Exception:  # noqa
                    raw = None
            dvh = fetch_div_hist(sid, token)   # 2026-11-20 含息報酬用
            mch = fetch_mcap_hist(sid, token, _ds(dt.date.fromisoformat(win_start) - dt.timedelta(days=15)),
                                  win_end or None) if include_mcap else []   # 2026-11-20 歷史市值
            pc = PatternCache(b)
            recs = []
            for e in range(buf, ev_end):
                ds = b.date[e]
                if ds < win_start or (win_end and ds >= win_end):
                    continue
                _rc = raw.get(ds) if raw else None
                if min_px > 0 and (_rc[0] if _rc else b.close[e]) < min_px:
                    continue
                if min_liq > 0:
                    s0 = max(0, e - 19)
                    if raw:
                        _rv = [raw.get(b.date[k]) for k in range(s0, e + 1)]
                        liq = sum(x[0] * x[1] for x in _rv if x) / max(1, sum(1 for x in _rv if x))
                    else:
                        liq = sum(b.close[k] * b.volume[k] for k in range(s0, e + 1)) / (e + 1 - s0)
                    if liq < min_liq:
                        continue
                ex = {'sector_bm': sector_bm}
                if include_div:
                    ex['divTotal'], ex['priceYoy1q'] = divergence_asof_us(rev, pxq, ds)
                if ehist is not None:
                    ex.update(earnings_feats(b, e, ehist))
                if pth is not None:
                    ex.update(pt_feats(b, e, pth))
                if 'shares' in evh:
                    ex.update(shares_feats(ds, evh['shares']))
                if 'grades' in evh:
                    ex.update(grade_feats(ds, evh['grades']))
                if 'insider' in evh:
                    ex.update(insider_feats(ds, evh['insider']))
                if vx:
                    ex['vix'] = vix_asof(vx, ds)
                    ex['vix20chg'] = vix_chg20(vx, ds)
                if ddm:
                    ex.update(ddm.get(ds) or {})
                if fqf:
                    ex.update(fqf(e))
                row, _ = build_flag_row(b, e, bm, pc, vp_params, ex)
                ec = b.close[e]
                row['entryClose'] = ec
                _s0 = max(0, e - 19)   # 2026-11-20 近20日平均成交金額（百萬美元），測成交量縮小股票池用
                row['dv20'] = sum(b.close[k] * b.volume[k] for k in range(_s0, e + 1)) / (e + 1 - _s0) / 1e6
                if raw:   # 2026-12-02 長期段落：當時的真實股價與成交金額
                    row['rawClose'] = _rc[0] if _rc else None
                    _rv = [raw.get(b.date[k]) for k in range(_s0, e + 1)]
                    row['dv20'] = sum(x[0] * x[1] for x in _rv if x) / max(1, sum(1 for x in _rv if x)) / 1e6
                row['entryOpen'] = b.open[e]   # 2026-11-20 隔日開盤成交回測用（下一列的 entryOpen＝隔天開盤）
                row['mcap'] = mcap_asof(mch, ds) if mch else None   # 2026-11-20 當天市值（十億美元）
                row['divEx'] = dvh.get(ds, 0.0)   # 2026-11-20 當天除息的每股現金股利（含息報酬＝(收盤＋股利)/前收）
                for h in HORIZONS:
                    row[f'ret{h}d'] = (b.close[e + h] - ec) / ec * 100 if (e + h < n and ec) else None
                row.update(exit_feats(b, e))
                recs.append(row)
            if not recs:
                return None, f'資料抓到了（{n}筆，最新到{b.date[-1]}），但沒有任何一天落在回測天數／流動性門檻範圍內'
            d = pd.DataFrame(recs)
            for c in d.columns:
                if c != 'evalDate':
                    d[c] = pd.to_numeric(d[c], errors='coerce').astype('float32')
            d.insert(1, 'stockId', sid)
            d.insert(2, 'name', names.get(sid, sid))
            _sec = (_ind_load().get(sid) or ['', ''])[0]   # 2026-11-20 回測多存類股（之後測同類股上限／類股內相對動能用）
            if not _sec:
                try:
                    _sec = fetch_profile(sid, token).get('sector') or ''
                except Exception:  # noqa
                    _sec = ''
            d.insert(3, 'sector', _sec)
            if delay:
                time.sleep(delay)
            return d, None
        except Exception as ex:  # noqa
            return None, str(ex)

    frames, fail_reasons = [], {}
    saved = failed = done = 0
    skip = {str(x) for x in (skip_ids or [])}
    done_ids = [x for x in map(str, universe) if x in skip]   # 2026-11-20 已完成（含失敗）的代號，存進度用
    done = len(done_ids)
    if prior is not None and len(prior):   # 接續中斷的回測：先放進已完成的紀錄
        frames.append(frame_arrays(prior))
        saved += len(prior)
    ck_left = [(-(-total * k // parts), k) for k in range(1, parts)] if on_part and parts > 1 else []
    ck_left = [tk for tk in ck_left if tk[0] > done]

    def ck_hit():
        while ck_left and done >= ck_left[0][0]:
            _, kk = ck_left.pop(0)
            try:
                on_part(kk, parts, done, total, frames, list(done_ids))
            except Exception:  # noqa
                pass
    from concurrent.futures import wait, FIRST_COMPLETED
    running = {}                      # sid -> 開始處理的時間（看門狗用）
    rlock = threading.Lock()

    def job(sid):
        with rlock:
            running[sid] = time.time()
        try:
            return one(sid)
        finally:
            with rlock:
                running.pop(sid, None)

    def fail(err):
        nonlocal failed
        failed += 1
        fail_reasons[err] = fail_reasons.get(err, 0) + 1

    # 看門狗：單檔處理超過 stock_timeout 秒就略過（不再等它）；整體超過 stall_timeout 秒沒有任何一檔完成就中止，
    # 並把卡住的代號回報出來——避免畫面停在某個進度卻看不出是慢還是卡死。
    t_start = last_progress = time.time()
    stopped_msg = None
    pool = ThreadPoolExecutor(max(1, workers))
    try:
        fut_sid = {pool.submit(job, sid): sid for sid in universe if str(sid) not in skip}
        pending = set(fut_sid)
        abandoned = set()
        while pending:
            done_set, pending = wait(pending, timeout=3, return_when=FIRST_COMPLETED)
            for fut in done_set:
                sid = fut_sid[fut]
                if sid in abandoned or fut.cancelled():
                    continue
                try:
                    d, err = fut.result()
                except Exception as ex:  # noqa
                    d, err = None, str(ex)
                done += 1
                done_ids.append(str(sid))
                last_progress = time.time()
                if d is not None:
                    saved += len(d)
                    frames.append(frame_arrays(d))
                    del d
                else:
                    fail(err)
                if on_progress:
                    on_progress(done, total, saved, failed, sid)
                ck_hit()
            now = time.time()
            with rlock:
                slow = [(sid_, now - t0) for sid_, t0 in running.items() if now - t0 > stock_timeout and sid_ not in abandoned]
            for sid_, _ in slow:      # 放棄等待這一檔（執行緒本身無法強制中止，但結果會被忽略）
                abandoned.add(sid_)
                done += 1
                done_ids.append(str(sid_))
                fail(f'逾時（超過{stock_timeout}秒沒有回應，已略過）')
                ck_hit()
                pending = {f for f in pending if fut_sid[f] != sid_}
                last_progress = now
            if on_progress:
                with rlock:
                    busy = sorted([kv for kv in running.items() if kv[0] not in abandoned], key=lambda kv: kv[1])
                el = now - t_start
                eta = el / done * (total - done) if done else None
                note = (f'已用 {el / 60:.1f} 分' + (f'，預估剩 {eta / 60:.0f} 分' if eta is not None else '')
                        + (f'｜處理中 {len(busy)} 檔，最久 {busy[0][0]} {now - busy[0][1]:.0f}秒' if busy else ''))
                on_progress(done, total, saved, failed, None, note)
            if should_stop and should_stop():
                stopped_msg = '使用者中止'
            elif done - len(skip) >= 10 and saved == 0 and failed >= 10:
                stopped_msg = '前10檔全部失敗（多半是 API Key／額度／方案問題）'
            elif now - last_progress > stall_timeout:
                with rlock:
                    stuck = ', '.join(k for k in running if k not in abandoned)
                stopped_msg = f'超過{stall_timeout // 60}分鐘沒有任何一檔完成（卡住的代號：{stuck or "無"}），已中止並保留已完成的結果'
            if stopped_msg:
                for f in pending:
                    f.cancel()
                if '前10檔' not in stopped_msg:
                    fail_reasons[stopped_msg] = fail_reasons.get(stopped_msg, 0) + 1
                break
    finally:
        pool.shutdown(wait=False, cancel_futures=True)   # 不等卡住的執行緒
        fut_sid = pending = None                         # 釋放 future 持有的結果，避免和 frames 重複佔記憶體
    if on_progress:
        on_progress(total, total, saved, failed, None, '')
    df = low_mem_concat(frames)   # 已依 evalDate、stockId 排序
    import gc
    gc.collect()
    if len(df):
        df['evalDate'] = df['evalDate'].astype(str)
    top = sorted(fail_reasons.items(), key=lambda kv: -kv[1])[:5]
    ev_err = '；'.join(f"{dict(shares='流通股數', grades='評等升降', insider='內部人交易')[k]} {v['fail']} 檔抓取失敗"
                       + ('（前20檔全部失敗已停止）' if v['off'] else '') + f"：{v['err']}"
                       for k, v in ev_state.items() if include_ev and v['fail']) or None
    fq_err = (f"財報品質／P/E（季報三張表）{fq_state['fail']} 檔抓取失敗" + ('，前20檔全部失敗已停止抓取' if fq_state['off'] else '')
              + f"：{fq_state['err']}") if include_fq and fq_state['fail'] else None
    pt_err = (f"目標價（price-target-news）{pt_state['fail']} 檔抓取失敗" + ('，前20檔全部失敗已停止抓取' if pt_state['off'] else '')
              + f"：{pt_state['err']}") if include_pt and pt_state['fail'] else None
    return df, dict(saved=saved, failed=failed, total=total, bm_err=bm_err, stopped=stopped_msg, pt_err=pt_err, ev_err=ev_err, fq_err=fq_err,
                    done_n=done, done_ids=done_ids,
                    vix_err=None if vx else 'VIX（^VIX）抓不到，VIX 條件這次不會出現',
                    top_fail=[f'{m}（{c}次）' for m, c in top])


# ════════════════════════════════════════════════════════════════════
#  批次分析（單檔）
# ════════════════════════════════════════════════════════════════════
def analyze_stock(sid, name, rows, bm, vp_params, extras_data):
    b = Bars(rows)
    e = b.n - 1
    ex = {'sector_bm': extras_data.get('sectorBenchmark'), 'tech': extras_data.get('tech')}
    rv, py_ = extras_data.get('revRange'), extras_data.get('priceYoYRange')
    # 旗標用「最新1季」：營收YoY − 均價YoY（跟回測的近1季定義一致）
    if py_ and py_[-1]['yoy'] is not None:
        ex['priceYoy1q'] = py_[-1]['yoy']
        if rv and rv[-1]['yoy'] is not None:
            ex['divTotal'] = rv[-1]['yoy'] - py_[-1]['yoy']
    pc = PatternCache(b)
    row, info = build_flag_row(b, e, bm, pc, vp_params, ex)
    ext = {k: v for k, v in extras_data.items() if k != 'sectorBenchmark'}
    return dict(stockId=sid, name=name, bars=b, row=row, info=info, total=info['dm']['score'], **ext)


def div_3q_total(r):
    rv, py_ = r.get('revRange'), r.get('priceYoYRange')
    if not (rv and py_):
        return None
    pk = {(p['year'], p['quarter']): p for p in py_}
    vals = [x['yoy'] - pk[(x['year'], x['quarter'])]['yoy'] for x in rv
            if x['yoy'] is not None and (x['year'], x['quarter']) in pk and pk[(x['year'], x['quarter'])]['yoy'] is not None]
    return sum(vals) if vals else None


def ensure_flagsets(results):
    """一次把所有股票的條件算好（向量化），存在 row['_flagset']；之後比對組合只要查集合。
    舊寫法是每檔、每類清單都重建一次 DataFrame 重算全部條件，1000 檔要 5000 次，摘要表要算 3 分鐘"""
    todo = [r for r in results if r.get('row') is not None and '_flagset' not in r['row']]
    if not todo:
        return
    F = build_condition_flags(pd.DataFrame([r['row'] for r in todo]))
    names = list(F.keys())
    mat = np.column_stack([F[k].to_numpy(dtype=bool) for k in names]) if names else np.zeros((len(todo), 0), bool)
    for i, r in enumerate(todo):
        r['row']['_flagset'] = frozenset(names[j] for j in np.flatnonzero(mat[i]))


def matched_combos(row, combos):
    fs = row.get('_flagset') if isinstance(row, dict) else None
    if fs is None:
        flags = build_condition_flags(pd.DataFrame([row]))
        fs = frozenset(k for k, v in flags.items() if bool(v.iloc[0]))
    return [idx for idx, combo in enumerate(combos) if all(c in fs for c in combo)]


def score_label(t):
    return '積極做多' if t >= 80 else '可考慮進場' if t >= 65 else '觀望' if t >= 50 else '不建議進場'


# ── 組合型態：依命中類別（S/#/M/W/F）的組合分級，依據三年回測（20日報酬，含 t(依日) 檢驗，2026-10-05 三年六段回測重新統計） ──
COMBO_STYLE_RULES = {'SWF': '進攻', 'S#W': '進攻', 'WF': '進攻', 'S': '進攻', 'SW': '穩健', 'W': '穩健', '#W': '穩健', 'F': '彩券', 'SF': '彩券', '#M': '彩券', 'S#MWF': '彩券', 'SMW': '彩券'}
COMBO_STYLE_ICON = {'進攻': '🚀進攻', '穩健': '🛡️穩健', '彩券': '🎲彩券'}
COMBO_STYLE_NOTE = {'進攻': '美股三年六段回測（2023-10～2026-09，約1660檔）：20日超額+0.4~3.8%、t(依日)2.9~6.6，SWF最佳（超額+2.6%、飆股率約7倍）；波動大（跌>10%約13~24%），宜分散',
                    '穩健': '美股三年六段回測：20日勝率55~67%、跌>10%約9~15%（全體12%）；SW最穩（六個半年都為正、t(依日)10.3），#W勝率最高（67%）',
                    '彩券': '美股三年六段回測：20日勝率43~51%、跌>10%約20~34%，飆股率高但期望值為負或接近0，宜避開或小部位'}


def combo_style(ms, mp, mm, mw, mf):
    key = ''.join(k for k, x in (('S', ms), ('#', mp), ('M', mm), ('W', mw), ('F', mf)) if x)
    return COMBO_STYLE_ICON.get(COMBO_STYLE_RULES.get(key, ''), '')


# ── 大盤狀態：先判斷大盤，再看命中的組合在「這種大盤」下回測是否有效 ──
MARKET_REGIMES = {1: ('①多頭', 'SPY 站上月線（MA20）與季線（MA60）'),
                  2: ('②多頭回檔', 'SPY 跌破月線、仍守住季線'),
                  3: ('③空頭反彈', 'SPY 站上月線、但仍在季線下'),
                  4: ('④空頭', 'SPY 跌破月線與季線')}
REGIME_ADVICE = {1: '追強勢最有效：S1/S2/S5、F飆股、CMF資金流、近20日強於大盤都有效；布林收窄類最差',
                 2: '最危險的狀態：動能股與飆股組合（F）幾乎全部轉負，只剩收斂型 S3（布林收窄）、S4（量縮）有效，宜降低部位',
                 3: '三年回測只有約20天，樣本太少，標籤僅供參考',
                 4: '買「中期強勢」與「短線超跌」最好，W擇時型在此時發揮作用；短線過熱、資金流等追高條件失效'}
REGIME_MIN_N = 50   # 該大盤狀態下回測樣本少於此數 → 不標示


def market_regime(row):
    """依 benchmarkAbove20／benchmarkAbove60 判斷大盤狀態 1～4；沒有大盤資料回傳 None"""
    a20, a60 = (row or {}).get('benchmarkAbove20'), (row or {}).get('benchmarkAbove60')
    if a20 is None or a60 is None:
        return None
    try:
        a20, a60 = int(a20) == 1, int(a60) == 1
    except Exception:  # noqa
        return None
    return 1 if (a20 and a60) else (2 if a60 else (3 if a20 else 4))


def regime_tag(combo, reg, K):
    """✅ 該大盤狀態下 t(依日)≥2 且超額為正／❌ 超額為負／⚠️ 其他；樣本不足回傳 ''"""
    if not reg:
        return ''
    row = (K.get('REGIME_STATS') or {}).get(combo_norm_key(combo))
    s = row[reg - 1] if row and len(row) >= reg else None
    if not s or s[0] < REGIME_MIN_N:
        return ''
    if s[3] is not None and s[3] >= 2 and s[2] > 0:
        return '✅'
    return '❌' if s[2] < 0 else '⚠️'


def regime_fit(groups, reg, K, show=4):
    """groups：[(代號前綴, 組合清單, 命中索引), ...] → ('✅2 S1 W3｜❌1 F12', ✅數, ❌數)"""
    if not reg:
        return '', 0, 0
    buckets = {'✅': [], '⚠️': [], '❌': []}
    for code, lst, idxs in groups:
        for i in idxs:
            t = regime_tag(lst[i], reg, K)
            if t:
                buckets[t].append(f'{code}{i + 1}')
    parts = []
    for t in ('✅', '❌', '⚠️'):
        v = buckets[t]
        if v:
            parts.append(f"{t}{len(v)} " + ' '.join(v[:show]) + (f' +{len(v) - show}' if len(v) > show else ''))
    return '｜'.join(parts), len(buckets['✅']), len(buckets['❌'])


def batch_market_regime(results):
    for r in results or []:
        reg = market_regime(r.get('row'))
        if reg:
            return reg
    return None


def regime_banner(reg):
    nm, desc = MARKET_REGIMES[reg]
    return f"🧭 今日大盤狀態：**{nm}**（{desc}）　→　{REGIME_ADVICE[reg]}。摘要表「大盤適用」欄：✅＝這種大盤下回測有效、❌＝回測為負、⚠️＝普通。"


# ════════════════════════════════════════════════════════════════════
#  大盤溫度計（全市場廣度）＋大盤K線位置（2026-10-19）
#  溫度計：把這次批次分析所有股票的訊號加總成「市場廣度」，跟三年回測每天的廣度分布比較（百分位），
#          偏熱指標越高越熱、偏冷指標越高越冷，合成 0（極冷）～100（過熱）。三年回測：廣度過熱後
#          未來20日大盤偏弱、極冷後偏強（反向指標）。需要批次清單夠廣（建議≥150檔，例如全市場／S&P500）。
#  K線位置：用大盤本身的收盤價判斷「超賣／正常／過熱」：距60日高點回檔≥10%、RSI(14)<35 或均線空頭排列＝超賣；
#          RSI>65＝過熱。超賣時買進的股票20日勝率明顯較高（主要來自大盤反彈，不是選股能力）。
#  MKT_CALIB：分位數與各區歷史統計由三年回測算出（K線位置的統計用等權大盤近似）。
# ════════════════════════════════════════════════════════════════════
MKT_CALIB = {"Q": {"平均多方力道": [41.62209, 48.11573, 49.00732, 49.78014, 50.36116, 51.01858, 51.47831, 51.8935, 52.30531, 52.70223, 52.97237, 53.27013, 53.76227, 54.14363, 54.85196, 55.53906, 56.21767, 57.0489, 58.4573, 61.51797, 71.207], "力道≥65比例": [0.02614, 0.07998, 0.11444, 0.14869, 0.1714, 0.18961, 0.20017, 0.21301, 0.22736, 0.23962, 0.25, 0.25953, 0.27214, 0.28571, 0.30042, 0.31831, 0.33442, 0.3529, 0.37612, 0.45384, 0.673], "買盤量比例": [0.03969, 0.08971, 0.11642, 0.14195, 0.1581, 0.17756, 0.19381, 0.20959, 0.22592, 0.23988, 0.25427, 0.2673, 0.28021, 0.29494, 0.31085, 0.32875, 0.34691, 0.36629, 0.40055, 0.46625, 0.60788], "多頭排列比例": [0.01065, 0.09688, 0.13691, 0.1767, 0.21651, 0.23733, 0.2599, 0.28603, 0.30667, 0.33005, 0.35229, 0.37097, 0.39081, 0.40728, 0.42458, 0.44465, 0.46904, 0.48587, 0.5111, 0.56029, 0.75602], "近高點比例": [0.0, 0.0715, 0.10064, 0.11879, 0.13623, 0.15744, 0.17327, 0.18833, 0.19699, 0.20842, 0.21632, 0.22515, 0.23475, 0.24745, 0.26609, 0.28866, 0.32485, 0.35311, 0.38565, 0.41914, 0.48088], "W命中比例": [0.05182, 0.11285, 0.13336, 0.15008, 0.16431, 0.17598, 0.1867, 0.19203, 0.2012, 0.21355, 0.22522, 0.23678, 0.25166, 0.26996, 0.3105, 0.38503, 0.47934, 0.52783, 0.56754, 0.60289, 0.87969], "布林低檔比例": [0.00866, 0.03001, 0.04942, 0.06457, 0.07757, 0.08749, 0.09822, 0.10894, 0.12046, 0.13516, 0.14763, 0.16238, 0.17804, 0.19628, 0.21873, 0.24745, 0.27102, 0.30618, 0.36315, 0.45635, 0.9061]}, "HEAT": ["平均多方力道", "力道≥65比例", "買盤量比例", "多頭排列比例", "近高點比例"], "COLD": ["W命中比例", "布林低檔比例"], "TEMP": {"極冷": {"days": 107, "mkt20": 3.05, "up": 72.0, "allWin": 60.5, "sWin": 64.2, "sN": 5864}, "偏冷": {"days": 183, "mkt20": 1.96, "up": 77.6, "allWin": 56.3, "sWin": 54.6, "sN": 16609}, "中性": {"days": 100, "mkt20": 0.9, "up": 68.0, "allWin": 51.0, "sWin": 54.4, "sN": 10521}, "偏熱": {"days": 224, "mkt20": 0.78, "up": 64.7, "allWin": 52.0, "sWin": 52.9, "sN": 23512}, "過熱": {"days": 108, "mkt20": 0.57, "up": 53.7, "allWin": 49.9, "sWin": 49.0, "sN": 10142}}, "KLINE": {"正常": {"days": 468, "mkt20": 1.01, "up": 68.6, "allWin": 52.8, "sWin": 53.5, "sN": 43761}, "過熱": {"days": 117, "mkt20": -0.31, "up": 51.3, "allWin": 46.3, "sWin": 48.8, "sN": 14953}, "超賣": {"days": 78, "mkt20": 3.54, "up": 76.9, "allWin": 62.1, "sWin": 65.8, "sN": 4223}}}
MKT_FLAG_OF = {'力道≥65比例': '多方力道≥65', '買盤量比例': '漲時量≥跌時量1.5倍(近20日)', '多頭排列比例': '均線多頭排列(5>20>60且站上月線)',
               '近高點比例': '距52週高點≤5%', '布林低檔比例': '布林通道低檔(≤20%)'}
MKT_MIN_STOCKS = 150
TEMP_ZONES = [(25, '極冷'), (45, '偏冷'), (55, '中性'), (75, '偏熱'), (101, '過熱')]


def _calib_pct(q, x):
    """x 在三年回測分布（21個分位數）中的百分位 0～1"""
    if x is None:
        return None
    q = list(q)
    if all(q[i] < q[i + 1] for i in range(20)):
        if x <= q[0]:
            return 0.0
        if x >= q[-1]:
            return 1.0
        for i in range(20):
            if q[i] <= x <= q[i + 1]:
                return (i + (x - q[i]) / (q[i + 1] - q[i])) / 20
    lo = sum(1 for v in q if v < x) / 20
    hi = sum(1 for v in q if v <= x) / 20
    return min(1.0, (lo + hi) / 2)


def market_temperature(results, K):
    """回傳 dict(n, temp, zone, comps={名稱:(數值, 百分位)}) ；股票數不足回傳 dict(n, temp=None)"""
    ensure_flagsets(results)
    rows = [r['row'] for r in results if r.get('row')]
    n = len(rows)
    if n < MKT_MIN_STOCKS:
        return dict(n=n, temp=None, zone=None, comps={})
    vals = {'平均多方力道': float(np.mean([r['total'] for r in results if r.get('row')]))}
    known = set(build_condition_flags(pd.DataFrame(rows)).keys())   # 欄位整欄都空的旗標不存在（跟回測一致）
    for nm, fl in MKT_FLAG_OF.items():
        if fl in known:
            vals[nm] = float(np.mean([fl in rw.get('_flagset', frozenset()) for rw in rows]))
    vals['W命中比例'] = float(np.mean([bool(matched_combos(rw, K.get('BT_WIN_COMBOS', []))) for rw in rows]))
    vals['F命中比例'] = float(np.mean([bool(matched_combos(rw, K.get('BT_HOT_COMBOS', []))) for rw in rows]))
    comps, hp, cp = {}, [], []
    for side, lst in (('HEAT', hp), ('COLD', cp)):
        for nm in MKT_CALIB[side]:
            if nm in vals:
                p = _calib_pct(MKT_CALIB['Q'][nm], vals[nm])
                comps[nm] = (vals[nm], p, side)
                lst.append(p)
    if not hp or not cp:
        return dict(n=n, temp=None, zone=None, comps=comps)
    temp = (np.mean(hp) - np.mean(cp) + 1) / 2 * 100
    zone = next(z for lim, z in TEMP_ZONES if temp < lim)
    return dict(n=n, temp=round(float(temp), 1), zone=zone, comps=comps)


def market_kline_position(closes):
    """大盤收盤價序列 → dict(zone, dd60, rsi, ma) ；資料不足回傳 None"""
    c = [float(x) for x in (closes or []) if x is not None]
    if len(c) < 61:
        return None
    ma = lambda n: sum(c[-n:]) / n
    ma5, ma20, ma60 = ma(5), ma(20), ma(60)
    dd60 = c[-1] / max(c[-60:]) - 1
    up = dn = None
    for i in range(1, len(c)):   # Wilder RSI(14)，用 EWM(alpha=1/14) 逐步算（跟回測一致）
        d = c[i] - c[i - 1]
        u, w = max(d, 0.0), max(-d, 0.0)
        up = u if up is None else up + (u - up) / 14
        dn = w if dn is None else dn + (w - dn) / 14
    rsi = 100.0 if not dn else 100 - 100 / (1 + up / dn)
    bear = ma5 < ma20 < ma60 and c[-1] < ma20
    bull = ma5 > ma20 > ma60 and c[-1] > ma20
    zone = '超賣' if (dd60 <= -0.10 or rsi < 35 or bear) else ('過熱' if rsi > 65 else '正常')
    return dict(zone=zone, dd60=round(dd60 * 100, 2), rsi=round(rsi, 1), ma='多頭排列' if bull else ('空頭排列' if bear else '糾結'))


def _zone_hist(kind, zone):
    s = MKT_CALIB[kind].get(zone)
    if not s:
        return ''
    return (f"歷史上未來20日等權大盤平均 {s['mkt20']:+.2f}%、上漲機率 {s['up']:.0f}%"
            + (f"、S選股型20日勝率 {s['sWin']:.1f}%" if s.get('sWin') is not None else '') + f"（{s['days']}天）")


def market_panel_lines(results, K):
    """批次分析摘要上方的大盤溫度計＋K線位置說明（文字列）"""
    lines = []
    bm = next((r.get('bm_close') for r in results if r.get('bm_close')), None)
    kp = market_kline_position(bm)
    mt = market_temperature(results, K)
    if mt['temp'] is not None:
        lines.append(f"🌡️ 大盤溫度計：**{mt['temp']:.0f}（{mt['zone']}）**，由 {mt['n']} 檔股票的訊號廣度算出 → {_zone_hist('TEMP', mt['zone'])}")
    else:
        lines.append(f"🌡️ 大盤溫度計：這次只分析 {mt['n']} 檔，少於 {MKT_MIN_STOCKS} 檔無法代表全市場（請用全市場／S&P500 等大清單）")
    if kp:
        lines.append(f"📉 大盤K線位置：**{kp['zone']}**（距60日高 {kp['dd60']:+.1f}%、RSI {kp['rsi']:.0f}、均線{kp['ma']}）→ {_zone_hist('KLINE', kp['zone'])}")
    vxr = next((r.get('vix') for r in results if r.get('vix')), None)
    if vxr:
        v = vxr[1][-1]
        z = '恐慌' if v >= 30 else ('偏高' if v >= 25 else ('偏低（過度樂觀）' if v < 15 else '正常'))
        lines.append(f"😱 VIX：**{v:.1f}（{z}）**　近一年區間 {min(vxr[1][-252:]):.1f}～{max(vxr[1][-252:]):.1f}"
                     "（VIX≥30 歷史上多半接近中期低點；<15 代表市場過度樂觀。VIX 條件已加入回測，待驗證後再納入建議持股）")
    _mpl = mp_panel_line(next((r.get('mkt_pred') for r in results if r.get('mkt_pred')), None))
    if _mpl:
        lines.append(_mpl)
    hot = (mt['zone'] in ('偏熱', '過熱')) + (kp is not None and kp['zone'] == '過熱')
    cold = (mt['zone'] in ('極冷', '偏冷')) + (kp is not None and kp['zone'] == '超賣')
    if cold == 2:
        lines.append('🟢 溫度計與K線都偏冷／超賣：歷史上之後反彈機率高，可提高部位，S選股型與W擇時型都適用')
    elif hot == 2:
        lines.append('🔴 溫度計與K線都偏熱／過熱：歷史上之後一個月偏弱，宜減碼、偏重穩健型組合')
    elif mt['zone'] or kp:
        lines.append('⚪ 訊號中性或不一致：維持正常部位，依「大盤適用」欄挑組合')
    return lines, mt, kp


MKT_POS_TEMP = {'極冷': 2, '偏冷': 1, '中性': 0, '偏熱': -1, '過熱': -2}
MKT_POS_KLINE = {'超賣': 2, '正常': 0, '過熱': -2}
MKT_POS_MAP = {4: (90, '大幅加碼'), 3: (80, '加碼'), 2: (70, '加碼'), 1: (60, '小幅加碼'), 0: (50, '維持'),
               -1: (40, '小幅減碼'), -2: (30, '減碼'), -3: (20, '減碼'), -4: (10, '大幅減碼')}


def market_position(mt, kp):
    """溫度計＋K線位置 → (建議持股%, 加減碼, 分數, 說明)；中性＝50%"""
    parts, sc = [], 0
    if mt and mt.get('zone'):
        v = MKT_POS_TEMP[mt['zone']]; sc += v; parts.append(f"溫度計{mt['zone']} {v:+d}")
    if kp:
        v = MKT_POS_KLINE[kp['zone']]; sc += v; parts.append(f"K線{kp['zone']} {v:+d}")
    if not parts:
        return None
    pct, act = MKT_POS_MAP[max(-4, min(4, sc))]
    return pct, act, sc, '、'.join(parts)


# ── 2026-11-03 美股過熱／反彈訊號燈：用大盤預測評分卡的即時讀數（數值＋歷史百分位），各四盞燈，不另外打 API ──
#    美股沒有融資／法人資料，改用 VIX、信用利差（HYG/IEF）、SPY 乖離與漲幅
def _hp(g, nm, d):
    v = g(nm, 'p')
    return d if v is None else v


def _hv(g, nm, d):
    v = g(nm)
    return d if v is None else v


HEAT_RULES = (
    ('過熱', '價格乖離', lambda g: _hp(g, '偏離200日均線%', 0) >= 90 or _hv(g, 'RSI14', 0) > 75, 'SPY 偏離200日均線在歷史前10%或 RSI>75'),
    ('過熱', '漲幅過快', lambda g: _hp(g, '近20日漲幅%', 0) >= 90, 'SPY 近20日漲幅在歷史前10%'),
    ('過熱', '情緒樂觀', lambda g: _hp(g, 'VIX', 100) <= 10 or _hv(g, 'VIX', 99) < 13, 'VIX 在歷史最低10%或低於13（沒人避險）'),
    ('過熱', '信用狂熱', lambda g: _hp(g, 'HYG/IEF近60日%', 0) >= 90, '垃圾債相對公債近60日漲幅在歷史前10%（追逐風險）'),
    ('反彈', '價格超跌', lambda g: _hv(g, '距一年高點%', 0) <= -15 or _hv(g, 'RSI14', 50) < 30, 'SPY 距一年高點跌≥15% 或 RSI<30'),
    ('反彈', '恐慌極端', lambda g: _hv(g, 'VIX', 0) >= 30 or _hp(g, 'VIX', 0) >= 90, 'VIX≥30 或在歷史最高10%'),
    ('反彈', '恐慌消退', lambda g: _hp(g, 'VIX', 0) >= 60 and _hp(g, 'VIX近20日變化', 100) <= 15, 'VIX 仍偏高但近20日明顯回落（恐慌高點已過）'),
    ('反彈', '信用壓力', lambda g: _hp(g, 'HYG/IEF近60日%', 100) <= 10, '垃圾債相對公債近60日跌幅在歷史最差10%（信用恐慌）'),
)


def heat_lights(pred):
    if not pred or pred.get('err') or not pred.get('det'):
        return None
    D = {d['name']: d for d in pred['det']}

    def g(nm, k='v'):
        d = D.get(nm)
        if not d:
            return None
        return d.get('pct') if k == 'p' else d.get('val')
    out = []
    for kind, nm, fn, why in HEAT_RULES:
        try:
            on = bool(fn(g))
        except Exception:  # noqa
            on = False
        out.append((kind, nm, on, why))
    return sum(1 for x in out if x[0] == '過熱' and x[2]), sum(1 for x in out if x[0] == '反彈' and x[2]), out


def heat_light_lines(pred):
    h = heat_lights(pred)
    if not h:
        return ['・🚦 過熱／反彈訊號燈：需要先在「🔮 大盤預測」建立評分卡（訊號燈用評分卡的即時讀數，不另外打 API）']
    nh, nr, L = h
    lamp = lambda kind, on: ('🔴' if kind == '過熱' else '🟢') if on else '⚪'
    hot = '　'.join(f'{lamp(k, on)}{nm}' for k, nm, on, _ in L if k == '過熱')
    reb = '　'.join(f'{lamp(k, on)}{nm}' for k, nm, on, _ in L if k == '反彈')
    if nr >= 3:
        verdict = '反彈條件多數成形：恐慌已到極端或開始消退，可分批佈局，等指數站回5日線確認'
    elif nr >= 2:
        verdict = '反彈條件開始出現：歷史上之後20～60日報酬較好（+1～4%）但震盪大，可分批加碼'
    elif nr == 1:
        verdict = '只亮1盞反彈燈：回測之後報酬跟平常差不多、震盪較大，先不加碼，等第2盞'
    elif nh >= 2:
        verdict = '過熱燈亮但美股回測顯示之後反而較平穩（過熱燈僅供參考）'
    else:
        verdict = '沒有明顯過熱或反彈訊號：依建議持股正常操作'
    on = [(nm, why) for _, nm, o, why in L if o]
    return [f"・🚦 **過熱訊號燈 {nh}/4**（僅供參考：2026-11-04 回測亮燈後跌幅反而較小）：{hot}", f"・🚦 **反彈訊號燈 {nr}/4**：{reb}",
            f"・訊號燈判讀：{verdict}" + ('（亮燈條件：' + '；'.join(f'{nm}＝{why}' for nm, why in on) + '）' if on else '')]


def dd_risk_lines(pred):
    """🛡️ 回撤風險燈（大盤指引用）"""
    d = (pred or {}).get('dd')
    if not d:
        return []
    icon = {'低': '🟢', '中': '🟡', '高': '🔴'}[d['level']]
    st_ = d.get('stat') or {}
    hist = (f"；歷史上這個等級之後20日跌≥5%機率 {st_['precA']}%（{st_['liftA']}倍）、60日跌≥10%機率 {st_['precB']}%（{st_['liftB']}倍）"
            if st_.get('precA') is not None else '')
    marks = '　'.join(('🔴' if nm in d['on'] else '⚪') + nm for nm in d['all'])
    ap = d.get('apply')
    if ap and (d.get('cut') or dd_apply_hit(ap, d)):
        act = f"→ 依評分卡驗證過的規則「{dd_rule_text(ap)}」，建議持股再減" + (f" {d['cut']}%" if d.get('cut') else '')
    elif ap:
        act = f"→ 減碼規則「{dd_rule_text(ap)}」（目前未達）"
    else:
        act = '→ 減碼規則回測未勝出，只供參考、不調整持股'
    return [f"・🛡️ **回撤風險 {icon}{d['level']}**（{d['k']}/{len(d['all'])}）：{marks}{hist} {act}"]


def heat_adjust(pos, pred):
    """2026-11-04 美股訊號燈門檻回測：過熱燈亮時之後反而更平穩（VIX低、信用寬鬆＝續漲）→ 不再減碼；
    2026-11-05 依門檻回測修正：反彈燈只亮1盞之後20日只多0.28%、60日反而少0.58%、跌≥5%機率多12個百分點 → 不加碼；
    亮≥2盞之後20／40／60日多 +1.1／+2.9／+4.2% → 固定 +10%（亮3盞跌≥5%機率46%，不再逐盞加）"""
    h = heat_lights(pred)
    if pos is None or not h:
        return pos, ''
    nh, nr, _ = h
    d = (pred or {}).get('dd') or {}
    ap = d.get('apply')
    cut = dd_cut_amount(ap, pos + (10 if nr >= 2 else 0)) if (ap and dd_apply_hit(ap, d)) else 0   # 2026-11-05 🛡️ 回撤風險：評分卡驗證過的減碼規則
    add = 10 if nr >= 2 else 0
    if not (add or cut):
        return pos, ''
    adj = max(0, min(100, pos + add - cut))
    note = '、'.join(x for x in (f'反彈訊號燈 {nr} 盞 +10%（≥2盞才加碼；過熱燈僅供參考）' if add else '',
                                 f"🛡️ {dd_rule_text(ap)}（回撤風險{d.get('level')} {d.get('k')}/{len(d.get('all') or [])}）−{cut}%" if cut else '') if x)
    return int(round(adj / 5) * 5), note



def heat_backtest(cols, raw, X, r, dd):
    """2026-11-04 訊號燈門檻回測：每天用「當時為止」的歷史百分位（不偷看未來）判斷各盞燈，看之後20日大盤報酬與期間最大跌幅。
    回傳 {base, lights:[...], hot:[...], reb:[...], combo:[...]}；沒有足夠資料回 None"""
    n = len(r)
    ok_idx = [i for i in range(n) if np.isfinite(r[i]) and np.isfinite(X[i]).sum() >= max(3, len(cols) // 2)]
    if len(ok_idx) < 250:
        return None
    nh_a, nr_a, on_a = [], [], []
    for i in ok_idx:
        det = [dict(name=nm, val=(float(raw[i, j]) if np.isfinite(raw[i, j]) else None),
                    pct=(round(float(X[i, j]) * 100) if np.isfinite(X[i, j]) else None)) for j, nm in enumerate(cols)]
        h = heat_lights(dict(det=det))
        nh_a.append(h[0]); nr_a.append(h[1]); on_a.append([x[2] for x in h[2]])
    rr, d5 = np.array([r[i] for i in ok_idx]), np.array([dd[i] for i in ok_idx])
    ex = {h: (np.array([_MP_EXT[h][i] for i in ok_idx]) if _MP_EXT.get(h) is not None else None) for h in MP_EXT_H}

    def em(a, m):
        if a is None:
            return None
        x = a[m]
        x = x[np.isfinite(x)]
        return round(float(x.mean()), 2) if len(x) >= 20 else None
    nh_a, nr_a, on_a = np.array(nh_a), np.array(nr_a), np.array(on_a, dtype=bool)

    def st_(m, **k):
        m = np.asarray(m, bool)
        if m.sum() < 20:
            return dict(k, n=int(m.sum()), ret=None, up=None, dd5=None, mdd=None)
        return dict(k, n=int(m.sum()), ret=round(float(rr[m].mean()), 2), up=round(float((rr[m] > 0).mean() * 100), 1),
                    dd5=round(float((d5[m] <= -5).mean() * 100), 1), mdd=round(float(d5[m].mean()), 2),
                    **{f'ret{h}': em(ex[h], m) for h in MP_EXT_H})
    out = dict(start=None, base=st_(np.ones(len(rr), bool), name='全部日子'))
    out['lights'] = [st_(on_a[:, j], kind=kind, name=nm, why=why) for j, (kind, nm, _, why) in enumerate(HEAT_RULES)]
    out['hot'] = [st_(nh_a == k if k < 3 else nh_a >= 3, name=f'過熱 {k if k < 3 else "3+"} 盞') for k in range(4)]
    out['reb'] = [st_(nr_a == k if k < 3 else nr_a >= 3, name=f'反彈 {k if k < 3 else "3+"} 盞') for k in range(4)]
    out['combo'] = [st_((nh_a >= 3) & (nr_a <= 1), name='過熱≥3且反彈≤1'),
                    st_((nr_a >= 2) & (nh_a <= 1), name='反彈≥2且過熱≤1'),
                    st_((nh_a == 0) & (nr_a == 0), name='全部不亮')]
    return out


# ── 2026-11-05 回撤預警成績單：每個訊號「亮燈後真的大跌」的比率（準確率）、「大跌前有亮燈」的比率（抓到率）、亮燈到低點幾天 ──
#    大跌A＝之後20日期間最大跌幅≥5%；大跌B＝之後60日期間最大跌幅≥10%。只用樣本外期間（風險模型有 walk-forward 分級的日子），
#    百分位一律用「當時為止」的歷史（不偷看未來）。提升倍數＝準確率／平常機率，≥1.5 才算有用的減碼訊號
DD_EVENTS = (('A', 20, -5.0), ('B', 60, -10.0))


def _fwd_mdd(v, h):
    n = len(v)
    out = np.full(n, np.nan)
    lag = np.full(n, np.nan)
    for i in range(n - h):
        w = v[i + 1:i + h + 1]
        k = int(np.argmin(w))
        out[i] = (w[k] / v[i] - 1) * 100
        lag[i] = k + 1
    return out, lag


# 2026-11-05 🛡️ 美股回撤風險燈（依美股成績單，2010 起樣本外：風險模型第1級 A／B 提升 1.74／1.73、VIX急升 1.84／1.73、跌破60日線 1.57／1.54；
#    殖利率倒掛 1.09／0.53 無預警力已拿掉）
#    ctx：q0＝風險模型級別（0＝最高風險）、below60＝SPY在60日線下、pct(名稱)＝歷史百分位(0～1)、val(名稱)＝數值
DD_SIGS = (
    ('風險模型第1級', lambda x: x['q0'] == 0),
    ('跌破60日線', lambda x: bool(x['below60'])),
    ('VIX急升', lambda x: (x['pct']('VIX近20日變化') if x['pct']('VIX近20日變化') is not None else 0) >= 0.9),
)
DD_OVERLAYS = ((1, 10), (2, 10), (2, 20), (2, 30), (3, 20), (3, 30), (3, 50))   # (回撤訊號≥k 個, 減碼%)；2026-11-06 加測減更多（30／50%）


def dd_sig_on(ctx):
    out = []
    for nm, fn in DD_SIGS:
        try:
            on = bool(fn(ctx))
        except Exception:  # noqa
            on = False
        out.append((nm, on))
    return out


def dd_level(k):
    return '低' if k == 0 else '中' if k == 1 else '高'


def dd_scorecard(cols, raw, X, c, q_risk):
    v = c.values.astype(float)
    n = len(v)
    if n != len(raw):
        return None
    ev = {k: _fwd_mdd(v, h) for k, h, _ in DD_EVENTS}
    ma = lambda w: pd.Series(v).rolling(w, min_periods=w).mean().values
    ma20, ma60 = ma(20), ma(60)
    J = {nm: j for j, nm in enumerate(cols)}
    pc = lambda nm: X[:, J[nm]] if nm in J else np.full(n, np.nan)
    rv = lambda nm: raw[:, J[nm]] if nm in J else np.full(n, np.nan)
    qr = np.asarray(q_risk) if q_risk is not None else np.full(n, -1)
    base = (qr >= 0) & np.isfinite(ev['A'][0])
    if base.sum() < 250:
        return None
    hl_on = {}
    for i in np.where(base)[0]:
        det = [dict(name=nm, val=(float(raw[i, j]) if np.isfinite(raw[i, j]) else None),
                    pct=(round(float(X[i, j]) * 100) if np.isfinite(X[i, j]) else None)) for j, nm in enumerate(cols)]
        h = heat_lights(dict(det=det))
        hl_on[i] = (h[0], h[1])
    hot2 = np.array([hl_on.get(i, (0, 0))[0] >= 2 for i in range(n)])
    reb2 = np.array([hl_on.get(i, (0, 0))[1] >= 2 for i in range(n)])
    below60 = v < ma60
    cnt = np.zeros(n, int)
    for i in np.where(base)[0]:
        ctx = dict(q0=int(qr[i]), below60=bool(below60[i]),
                   pct=lambda nm, i=i: (float(X[i, J[nm]]) if nm in J and np.isfinite(X[i, J[nm]]) else None),
                   val=lambda nm, i=i: (float(raw[i, J[nm]]) if nm in J and np.isfinite(raw[i, J[nm]]) else None))
        cnt[i] = sum(on for _, on in dd_sig_on(ctx))
    with np.errstate(invalid='ignore'):
        S = [
            ('風險模型', '最高風險級（5級中第1級）', qr == 0),
            ('風險模型', '風險較高（第1～2級）', (qr >= 0) & (qr <= 1)),
            ('訊號燈', '🔴 過熱燈≥2盞（對照）', hot2),
            ('訊號燈', '🟢 反彈燈≥2盞（對照）', reb2),
            ('價格', '指數跌破20日線', v < ma20),
            ('價格', '指數跌破60日線', v < ma60),
            ('價格', '距一年高點跌≥10%', rv('距一年高點%') <= -10),
            ('波動', '60日波動率在歷史前10%', pc('60日波動率%') >= 0.9),
            ('波動', 'VIX在歷史前10%', pc('VIX') >= 0.9),
            ('波動', 'VIX近20日急升（前10%）', pc('VIX近20日變化') >= 0.9),
            ('波動', 'VIX<13（情緒樂觀）', rv('VIX') < 13),
            ('信用', '垃圾債相對公債60日最差10%', pc('HYG/IEF近60日%') <= 0.1),
            ('信用', '垃圾債相對公債60日轉弱（≤25%）', pc('HYG/IEF近60日%') <= 0.25),
            ('利率', '殖利率倒掛（10年−2年<0）', rv('10年−2年利差') < 0),
            ('🛡️ 回撤風險', '低（3個回撤訊號都不亮）', cnt == 0),
            ('🛡️ 回撤風險', '中（亮1個）', cnt == 1),
            ('🛡️ 回撤風險', '高（亮≥2個）', cnt >= 2),
            ('🛡️ 回撤風險', '亮≥3個', cnt >= 3),
        ]
    out = dict(n=int(base.sum()), events={})
    for k, h, th in DD_EVENTS:
        e = ev[k][0][base] <= th
        out['events'][k] = dict(h=h, th=th, rate=round(float(e.mean() * 100), 1), n=int(e.sum()))
    rows = []
    for grp, nm, m in S:
        m = np.asarray(m, bool) & base
        if m.sum() < 20:
            continue
        r = dict(grp=grp, name=nm, days=int(m.sum()), share=round(float(m.sum() / base.sum() * 100), 1))
        for k, h, th in DD_EVENTS:
            d, lag = ev[k]
            ok = base & np.isfinite(d)
            e = (d <= th) & ok
            mm = m & ok
            if mm.sum() < 20 or e.sum() < 5:
                continue
            prec = e[mm].mean()
            r[f'prec{k}'] = round(float(prec * 100), 1)
            r[f'lift{k}'] = round(float(prec / e[ok].mean()), 2) if e[ok].mean() > 0 else None
            r[f'rec{k}'] = round(float(mm[e].mean() * 100), 1)
            r[f'mdd{k}'] = round(float(d[mm].mean()), 2)
            hit = mm & e
            r[f'lead{k}'] = round(float(lag[hit].mean()), 1) if hit.sum() else None
        rows.append(r)
    out['rows'] = rows
    # 減碼規則模擬：回撤訊號≥k 個時持股再減 x%（隔天生效、空手報酬算0），跟原本策略比夏普與最大回撤
    rd = np.full(n, np.nan)
    rd[:-1] = v[1:] / v[:-1] - 1
    mask = (np.arange(n) >= MP_WARM) & np.isfinite(rd) & (qr >= 0)
    vcol = rv('60日波動率%')
    vmed = pd.Series(vcol).expanding(min_periods=MP_MIN_HIST).median().values
    with np.errstate(invalid='ignore', divide='ignore'):
        vt = np.clip(vmed / vcol, 0.3, 1.0)
    bases = {'平衡（波動率目標）': np.where(np.isfinite(vt), vt, 1.0), '永遠滿倉': np.ones(n)}
    sims = []
    for bn, bp in bases.items():
        b0 = _mp_metrics(bp, rd, mask)
        if not b0:
            continue
        sims.append(dict(base=bn, rule='不減碼（原本）', **b0))
        for k, cut in DD_OVERLAYS:
            mt = _mp_metrics(np.where(cnt >= k, np.maximum(bp - cut / 100.0, 0.0), bp), rd, mask)
            if mt:
                sims.append(dict(base=bn, rule=f'回撤訊號≥{k}個 減碼{cut}%', k=k, cut=cut, dsharpe=round(mt['sharpe'] - b0['sharpe'], 2),
                                 dmdd=round(mt['mdd'] - b0['mdd'], 2), **mt))
        # 2026-11-05 比照台股：「SPY跌破60日線持股減半」，站回要連1／2／3日才恢復，三種都放進候選由回測挑
        for n_ in DD_B60_NS:
            bh_ = pd.Series(below60.astype(float)).rolling(n_, min_periods=1).max().values > 0
            mt = _mp_metrics(np.where(bh_, bp * 0.5, bp), rd, mask)
            if mt:
                sims.append(dict(base=bn, rule=dd_rule_text(dict(ov='b60half', n=n_)), ov='b60half', n=n_, k=1, cut=50,
                                 dsharpe=round(mt['sharpe'] - b0['sharpe'], 2), dmdd=round(mt['mdd'] - b0['mdd'], 2), **mt))
    out['sim'] = sims
    # 2026-11-05 依持股偏好各挑一個減碼規則（都要最大回撤改善≥2個百分點）：
    #   平衡＝平衡策略上夏普最高（夏普不降）；控制回撤＝平衡策略上回撤改善最多（夏普≥原本−0.02）；報酬優先＝滿倉上夏普最高（夏普不降）
    def pick(base, key, min_ds):
        c_ = [x for x in sims if x['base'].startswith(base) and x.get('k') and x['dsharpe'] >= min_ds and x['dmdd'] >= 2]
        b_ = max(c_, key=key) if c_ else None
        return None if not b_ else dict(k=b_['k'], cut=b_['cut'], dsharpe=b_['dsharpe'], dmdd=b_['dmdd'], base=base, ov=b_.get('ov'), n=b_.get('n'))
    out['apply_by'] = {'平衡': pick('平衡', lambda x: (x['sharpe'], x['dmdd'], x['cagr']), 0.0),
                       '控制回撤': pick('平衡', lambda x: (x['dmdd'], x['dsharpe'], x['cagr']), -0.02),
                       '報酬優先': pick('永遠滿倉', lambda x: (x['sharpe'], x['dmdd'], x['cagr']), 0.0)}
    out['apply'] = out['apply_by']['平衡']
    return out


DD_B60_NS = (1, 2, 3)   # 2026-11-05 跌破60日線減半後，要連續幾天收在60日線上才恢復持股（候選，由回測挑）


def dd_rule_text(ap):
    if ap.get('ov') == 'b60half':
        n_ = ap.get('n') or 1
        return '跌破60日線 持股減半（' + ('站回1天就恢復' if n_ == 1 else f'連{n_}日站回才恢復') + '）'
    return f"回撤訊號≥{ap['k']}個 減碼{ap['cut']}%"


def dd_apply_hit(ap, d):
    """規則今天是否成立 → 要扣的百分點（持股減半時依目前持股算）"""
    if not ap:
        return False
    if ap.get('ov') == 'b60half':
        return bool(d.get('below60h') if d.get('below60h') is not None else d.get('below60'))
    return d.get('k', 0) >= ap['k']


def dd_cut_amount(ap, pos):
    if ap.get('ov') == 'b60half':
        return int(pos - round(pos * 0.5 / 5) * 5) if pos is not None else 50
    return ap['cut']


def dd_apply_for(dc, pref=None):
    """依目前持股偏好取回撤減碼規則（舊評分卡沒有 apply_by 時用 apply，報酬優先不減）"""
    if not isinstance(dc, dict):
        return None
    pref = pref or get_mp_pref()
    key = '報酬優先' if pref.startswith('報酬優先') else '控制回撤' if pref.startswith('控制回撤') else '平衡'
    ab = dc.get('apply_by')
    if ab is None:
        return None if key == '報酬優先' else dc.get('apply')
    return ab.get(key)


def dd_scorecard_frame(ds):
    """→ (說明, DataFrame)"""
    A, B = ds['events']['A'], ds['events']['B']
    txt = (f"樣本外 {ds['n']} 天：平常有 {A['rate']}% 的日子之後20日內會跌≥5%（大跌A），{B['rate']}% 的日子之後60日內會跌≥10%（大跌B）。"
           '準確率＝亮燈後真的大跌的比率；提升倍數＝準確率÷平常機率（≥1.5 才算有用的減碼訊號，<1 代表亮燈反而比較安全）；'
           '抓到率＝所有大跌日子裡，事前有亮燈的比率；到低點天數＝亮燈且真的大跌時，平均幾天後到最低點（越長越有時間反應）。')
    df = pd.DataFrame([{'類別': r['grp'], '訊號': r['name'], '亮燈天數': r['days'], '亮燈比率%': r['share'],
                        '大跌A準確率%': r.get('precA'), 'A提升倍數': r.get('liftA'), 'A抓到率%': r.get('recA'), 'A平均最大跌%': r.get('mddA'), 'A到低點天數': r.get('leadA'),
                        '大跌B準確率%': r.get('precB'), 'B提升倍數': r.get('liftB'), 'B抓到率%': r.get('recB'), 'B平均最大跌%': r.get('mddB'), 'B到低點天數': r.get('leadB')}
                       for r in ds['rows']])
    sm = pd.DataFrame([{'基礎策略': x['base'], '減碼規則': x['rule'], '年化報酬%': x['cagr'], '最大回撤%': x['mdd'], '夏普': x['sharpe'],
                        '夏普變化': x.get('dsharpe'), '回撤改善(百分點)': x.get('dmdd'), '平均持股%': x['avgpos']} for x in ds.get('sim') or []])
    ab = ds.get('apply_by') or {'平衡': ds.get('apply')}
    f_ = lambda nm, a: (f"{nm}＝✅「{dd_rule_text(a)}」（夏普 {a['dsharpe']:+.2f}、回撤改善 {a['dmdd']:.1f} 個百分點）" if a
                        else f'{nm}＝❌ 沒有規則勝出（只顯示、不調整）')
    txt2 = ('減碼規則模擬（樣本外，隔天生效；依持股偏好各挑一個，回撤都要改善≥2個百分點）：'
            + '；'.join(f_(nm + crit, ab.get(nm)) for nm, crit in (('平衡', '（夏普最高）'), ('控制回撤', '（回撤改善最多）'), ('報酬優先', '（滿倉上夏普最高）')) if nm in ab)
            + ' → 目前偏好的建議持股會自動扣')
    return txt, df, txt2, sm


def heat_backtest_frames(hb):
    """→ (說明文字, [DataFrame...]) 給 Streamlit 顯示"""
    b = hb['base']
    dif = lambda x, k: None if x.get(k) is None or b.get(k) is None else round(x[k] - b[k], 2)
    rows = lambda L: pd.DataFrame([dict(項目=(x.get('kind', '') + '・' if x.get('kind') else '') + x['name'], 天數=x['n'], 之後20日平均報酬=x['ret'],
                                        比全部=dif(x, 'ret'), 之後40日平均報酬=x.get('ret40'), 比全部_40日=dif(x, 'ret40'),
                                        之後60日平均報酬=x.get('ret60'), 比全部_60日=dif(x, 'ret60'), 上漲機率=x['up'], 期間跌5以上機率=x['dd5'], 比全部_跌5=dif(x, 'dd5'), 平均最大跌幅=x['mdd']) for x in L])
    txt = (f"全部 {b['n']} 天：之後20日平均 {b['ret']}%（40日 {b.get('ret40')}%、60日 {b.get('ret60')}%）、上漲機率 {b['up']}%、期間跌≥5%機率 {b['dd5']}%、平均最大跌幅 {b['mdd']}%。"
           '過熱燈有效＝亮燈時「跌≥5%機率」明顯高於全部（比全部_跌5 為正）；反彈燈有效＝亮燈時之後報酬高於全部（比全部 為正）。')
    return txt, [rows(hb['lights']), rows(hb['hot'] + hb['reb']), rows(hb['combo'])]

def market_verdict(mt, kp, pred):
    """2026-11-04 美股版：過熱燈回測無效，綜合判斷只看價格面＋反彈燈"""
    h = heat_lights(pred)
    if not h:
        return None
    nh, nr, _ = h
    tz, kz = (mt or {}).get('zone'), (kp or {}).get('zone')
    cheap = kz == '超賣' or tz in ('極冷', '偏冷')
    rich = kz == '過熱' or tz in ('偏熱', '過熱')
    if cheap and nr >= 2:
        return '🧭 綜合判斷：**價格超賣＋恐慌到位** → 歷史上之後報酬最好的區間（但震盪大），可分批提高部位'
    if cheap:
        return '🧭 綜合判斷：**價格偏低、恐慌未到極端** → 可逢低分批，VIX 急升時再加碼'
    if nr >= 2:
        return '🧭 綜合判斷：**價格中性、恐慌訊號多** → 歷史上之後報酬較好，可逐步提高部位，留意震盪'
    if rich:
        return '🧭 綜合判斷：**價格偏熱** → 美股回測顯示平穩上漲時常續漲，照常操作、不追高即可'
    return '🧭 綜合判斷：價格與情緒都沒有極端訊號 → 正常部位'


def market_guide_lines(mt, kp, pred=None):
    """大盤指引：把溫度計＋K線位置翻成白話（判定理由、操作建議、接下來要觀察什麼）；
    大盤預測評分卡樣本外驗證有效時，建議持股改用評分卡"""
    out = []
    ps = market_position(mt, kp)
    _heat = heat_light_lines(pred) + dd_risk_lines(pred)
    _vd = market_verdict(mt, kp, pred)
    if _vd:
        out.append(_vd)
    if pred and not pred.get('err') and pred.get('valid') and pred.get('models'):
        out.append(mp_guide_text(pred, ps[0] if ps else None))
        ps = None
    if ps:
        _adj, _why = heat_adjust(ps[0], pred)
        if _why and _adj != ps[0]:
            ps = (_adj, '依訊號燈調整', ps[2], ps[3] + f'；溫度計＋K線原本 {ps[0]}%，{_why}')
        out.append(f"・**建議持股 {ps[0]}%（{ps[1]}）**　分數 {ps[2]:+d}（{ps[3]}；中性＝50%，每 ±1 分調 10%）"
                   + ('' if (mt and mt.get('zone')) else '　⚠️ 溫度計樣本不足，只依K線判斷')
                   + '　📌 這是**大盤部位（SPY／VOO 等 ETF）**的建議；**因子選股 20 檔維持 100%**（回測：滿倉年化約29%，減碼規則都少賺、回撤只少一點）')
    if kp:
        dd, rsi, ma = kp['dd60'], kp['rsi'], kp['ma']
        why = [f"距60日高 {dd:+.1f}%（{'已達' if dd <= -10 else '未達'} -10% 超賣門檻）",
               f"RSI {rsi:.0f}（{'<35 超賣' if rsi < 35 else '>65 過熱' if rsi > 65 else '介於35～65'}）",
               f"均線{ma}" + ('（空頭排列＝超賣條件）' if ma == '空頭排列' else '')]
        mean = {'正常': '不在超賣也不在過熱，沒有明顯方向優勢，歷史統計大致等於平常水準',
                '超賣': '已進入超賣區，歷史上之後20日反彈機率高，是較好的進場區',
                '過熱': 'RSI 過熱，歷史上之後一個月大盤平均偏弱，追高風險較大'}[kp['zone']]
        out.append(f"・K線位置「{kp['zone']}」：" + '、'.join(why) + ' → ' + mean)
    if mt and mt.get('zone'):
        z = mt['zone']
        mean = {'極冷': '多數個股弱勢、低檔訊號多，歷史上是之後報酬最好的區間',
                '偏冷': '整體偏弱、略偏低檔，歷史上之後報酬略優於平常',
                '中性': '多空力道均衡',
                '偏熱': '多數個股已走強，之後報酬略低於平常',
                '過熱': '廣度過熱、強勢股比例偏高，歷史上之後報酬最差'}[z]
        out.append(f"・溫度計「{z}」：{mean}")
    tz = mt.get('zone') if mt else None
    kz = kp['zone'] if kp else None
    cold_t, hot_t = tz in ('極冷', '偏冷'), tz in ('偏熱', '過熱')
    if kz == '超賣' and cold_t:
        act = '兩者都在低檔：較好的進場區，可提高部位，S選股型與W擇時型都適用'
    elif kz == '過熱' and hot_t:
        act = '兩者都過熱：宜減碼，新部位偏重S選股型中「大盤適用✅」的組合'
    elif kz == '超賣':
        act = 'K線超賣但廣度未冷：可能是少數權值股拖累，分批試單，等溫度計轉冷再加碼'
    elif kz == '過熱':
        act = 'K線過熱但廣度未熱：指數靠少數權值股撐盤，個股不宜追高'
    elif cold_t:
        act = '整理中、略偏低檔：部位可略高於中性，照常使用S選股型組合'
    elif hot_t:
        act = '指數不過熱但個股廣度偏熱：照常操作，留意K線RSI是否轉過熱'
    else:
        act = '中性：維持正常部位，依「大盤適用」欄挑組合'
    out.append('・操作建議：' + act)
    if kp:
        w = []
        if kp['zone'] != '超賣':
            need = (0.9 / (1 + kp['dd60'] / 100) - 1) * 100
            w.append(f"指數再跌約 {abs(need):.1f}%（距60日高達-10%）或 RSI 跌破35 → 轉「超賣」")
        if kp['zone'] != '過熱':
            w.append('RSI 升破65 → 轉「過熱」')
        if kp['ma'] == '糾結':
            w.append('均線糾結待選邊：站穩20MA轉多頭排列偏多；跌破並形成空頭排列即轉超賣訊號')
        elif kp['ma'] == '多頭排列':
            w.append('均線多頭排列：跌破20MA才需轉保守')
        else:
            w.append('均線空頭排列：重新站回20MA才算止跌')
        if kp['zone'] != '超賣' and not cold_t:
            w.append('最佳時機＝K線「超賣」且溫度計同時「偏冷／極冷」')
        out.append('・接下來觀察：' + '；'.join(w))
    out += _heat
    return out


# ── 大盤預測評分卡：美股的大盤指標 ──
MP_FILE_NAME = 'market_scorecard_us.json'
MP_MARKET = '美股'
MP_DESC = 'SPY 位置與動能、VIX、10年−2年公債利差、HYG/IEF 信用指標'
MP_LIVE_COST = '10 次 API'


def _mpf(v):
    try:
        x = float(v)
        return x if math.isfinite(x) else None
    except Exception:  # noqa
        return None


def mp_fetch(token, years, log=None):
    start = dt.date.today() - dt.timedelta(days=int(years * 365.25))
    H = {'idx': fetch_price('SPY', token, start=start)}
    for k, sym in (('vix', '^VIX'), ('hyg', 'HYG'), ('ief', 'IEF')):
        try:
            H[k] = fetch_price(sym, token, start=start)
        except Exception:  # noqa
            H[k] = None
    tr, d0 = [], start
    try:   # /treasury-rates 一次最多約3個月 → 分段抓
        while d0 <= dt.date.today():
            d1 = min(dt.date.today(), d0 + dt.timedelta(days=89))
            j = fmp_get('/treasury-rates', {'from': _ds(d0), 'to': _ds(d1)}, token)
            tr += j if isinstance(j, list) else []
            d0 = d1 + dt.timedelta(days=1)
    except Exception:  # noqa
        pass
    H['tr'] = tr
    return H


def mp_features(H):
    F, c = mp_price_feats([r['date'] for r in H['idx']], [r['close'] for r in H['idx']])
    if H.get('vix'):
        v = mp_align(F.index, [r['date'] for r in H['vix']], [r['close'] for r in H['vix']])
        F['VIX'] = v
        F['VIX近20日變化'] = v - v.shift(20)
    if H.get('tr'):
        rows = sorted({str(x.get('date'))[:10]: x for x in H['tr'] if x.get('date')}.items())
        sp = [((_mpf(x.get('year10')) if _mpf(x.get('year10')) is not None else np.nan) - (_mpf(x.get('year2')) if _mpf(x.get('year2')) is not None else np.nan)) for _, x in rows]
        if rows:
            F['10年−2年利差'] = mp_align(F.index, [k for k, _ in rows], sp)
    if H.get('hyg') and H.get('ief'):
        h = mp_align(F.index, [r['date'] for r in H['hyg']], [r['close'] for r in H['hyg']])
        i_ = mp_align(F.index, [r['date'] for r in H['ief']], [r['close'] for r in H['ief']])
        ratio = h / i_
        F['HYG/IEF近60日%'] = (ratio / ratio.shift(60) - 1) * 100
    return F, c


# ════════════════════════════════════════════════════════════════════
#  🔮 大盤預測評分卡（2026-10-22）：用 10 年以上的大盤層級指標，逐段往前推（walk-forward）做樣本外驗證
#  每個指標轉成「在自己過去分布裡的百分位」；每半年用「到當時為止」的資料重算各指標跟未來20日報酬的
#  等級相關（IC），前後兩半都同方向且 |IC|≥0.03 才給權重；訓練期最後 20 天不用（避免標籤偷看測試期）。
#  分數＝Σ 權重×(百分位−0.5)，−1～+1；樣本外依分數分五級，看各級之後20日的實際表現，
#  五級表現單調（等級相關≥0.7）且樣本外 IC≥0.05 才算有效 → 建議持股改用評分卡
# ════════════════════════════════════════════════════════════════════
MP_WARM = 750      # 前約3年只當訓練，不出預測
MP_STEP = 126      # 每半年重訓一次
MP_EMB = 20        # 訓練期最後20天不用
MP_MIN_IC = 0.03
MP_MIN_HIST = 250  # 指標至少有 250 天歷史才算百分位
MP_POS = [30, 40, 50, 65, 80]   # 樣本外五級（最差→最好）對應的建議持股%
MP_SCHEMES = {'積極（30/40/50/65/80%）': [30, 40, 50, 65, 80], '溫和（50/55/60/65/70%）': [50, 55, 60, 65, 70],
              '逆向（80/65/50/40/30%）': [80, 65, 50, 40, 30]}   # 2026-11-04 逆向：風險越高持股越高（美股風險第1級之後60日 +5.4%）
MP_VT_NAME = '波動率目標（不靠模型）'
MP_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), MP_FILE_NAME)


def _rsi_arr(c, n=14):
    out = np.full(len(c), np.nan)
    up = dn = None
    for i in range(1, len(c)):
        d = c[i] - c[i - 1]
        u, w = max(d, 0.0), max(-d, 0.0)
        up = u if up is None else up + (u - up) / n
        dn = w if dn is None else dn + (w - dn) / n
        out[i] = 100.0 if not dn else 100 - 100 / (1 + up / dn)
    return out


def mp_price_feats(dates, close):
    c = pd.Series(np.asarray(close, dtype=float), index=list(dates))
    f = pd.DataFrame(index=c.index)
    f['距一年高點%'] = (c / c.rolling(252, min_periods=200).max() - 1) * 100
    f['偏離200日均線%'] = (c / c.rolling(200, min_periods=180).mean() - 1) * 100
    f['RSI14'] = _rsi_arr(c.values)
    f['近20日漲幅%'] = (c / c.shift(20) - 1) * 100
    f['60日波動率%'] = c.pct_change().rolling(60, min_periods=50).std() * math.sqrt(252) * 100
    return f, c


def mp_align(index, dates, vals, lag=0):
    """把另一條日資料對齊到主序列日期（用當天或之前最近一筆；lag=1＝只用前一個交易日以前的，收盤後才公布的籌碼用）"""
    s = pd.Series(np.asarray(vals, dtype=float), index=list(dates))
    s = s[~s.index.duplicated(keep='last')].sort_index()
    out = s.reindex(sorted(set(index) | set(s.index))).ffill().reindex(index)
    return out.shift(lag) if lag else out


def mp_targets(c):
    v = c.values.astype(float)
    n = len(v)
    r20, d20 = np.full(n, np.nan), np.full(n, np.nan)
    for i in range(n - 20):
        r20[i] = (v[i + 20] / v[i] - 1) * 100
        d20[i] = (v[i + 1:i + 21].min() / v[i] - 1) * 100
    return r20, d20


MP_EXT_H = (40, 60)   # 2026-11-04 大盤回測另外列出 40／60 日後報酬（模型仍以 20 日訓練）
_MP_EXT = {}


def mp_ret_h(c, h):
    v = c.values.astype(float)
    out = np.full(len(v), np.nan)
    if len(v) > h:
        out[:-h] = (v[h:] / v[:-h] - 1) * 100
    return out


def _ext_mean(h, sel):
    a = _MP_EXT.get(h)
    if a is None:
        return None
    x = a[sel]
    x = x[np.isfinite(x)]
    return round(float(x.mean()), 2) if len(x) >= 20 else None


def _mp_pct_expanding(x):
    srt, out = [], np.full(len(x), np.nan)
    for i, v in enumerate(x):
        if np.isfinite(v):
            if len(srt) >= MP_MIN_HIST:
                out[i] = bisect.bisect_left(srt, v) / len(srt)
            bisect.insort(srt, v)
    return out


def _mp_rank(a):
    return pd.Series(a).rank().values


def _mp_spear(a, b, min_n=60):
    m = np.isfinite(a) & np.isfinite(b)
    if m.sum() < min_n:
        return float('nan')
    ra, rb = _mp_rank(a[m]), _mp_rank(b[m])
    sa, sb = ra.std(), rb.std()
    return float(((ra - ra.mean()) * (rb - rb.mean())).mean() / (sa * sb)) if sa > 0 and sb > 0 else float('nan')


def _mp_weights(X, y, tr):
    k = X.shape[1]
    w, ics = np.zeros(k), np.full(k, np.nan)
    h = len(tr) // 2
    for j in range(k):
        ic = _mp_spear(X[tr, j], y[tr])
        a, b = _mp_spear(X[tr[:h], j], y[tr[:h]]), _mp_spear(X[tr[h:], j], y[tr[h:]])
        ics[j] = ic
        if np.isfinite(ic) and abs(ic) >= MP_MIN_IC and np.isfinite(a) and np.isfinite(b) and np.sign(a) == np.sign(b) == np.sign(ic):
            w[j] = ic
    return w, ics


def _mp_score(X, w, rows):
    tot = np.abs(w).sum()
    if tot == 0:
        return np.zeros(len(rows))
    Z = X[rows] - 0.5
    Z = np.where(np.isfinite(Z), Z, 0.0)
    return Z @ w / tot * 2


MP_MODELS = (('ret', '報酬模型', '未來20日報酬'), ('risk', '風險模型', '未來20日最大跌幅'))
# 風險模型不從資料學權重（各期間 IC 方向會翻來翻去，學出來的權重樣本外常常反向），
# 改用市場常識固定方向、等權：+1＝數值越高之後跌幅越小，−1＝數值越高風險越大；walk-forward 只用來驗證，不調參數
MP_RISK_PRIOR = {'距一年高點%': 1, '偏離200日均線%': 1, '60日波動率%': -1, 'VIX': -1, 'VIX近20日變化': -1, 'HYG/IEF近60日%': 1}


def _mp_model(X, y, r, dd, n, idx, kind, fixed=None):
    """kind='ret'：預測未來20日報酬；'risk'：預測未來20日期間最大跌幅（分數高＝跌幅小＝風險低）"""
    k = X.shape[1]
    pred = np.full(n, np.nan)
    qwf = np.full(n, -1)          # 持股模擬用的分級：每段只用訓練期分數的五分位當切點
    folds, stab_hit, stab_n = [], np.zeros(k), np.zeros(k)
    for t in range(MP_WARM, n, MP_STEP):
        tr = np.arange(0, max(0, t - MP_EMB))
        te = np.arange(t, min(n, t + MP_STEP))
        w = fixed if fixed is not None else _mp_weights(X, y, tr)[0]
        pred[te] = _mp_score(X, w, te)
        has = np.isfinite(X[tr]).any(axis=1)
        if has.sum() >= MP_MIN_HIST:
            ed = np.quantile(_mp_score(X, w, tr)[has], [0.2, 0.4, 0.6, 0.8])
            qwf[te] = np.searchsorted(ed, pred[te], side='right')
        for j in range(k):
            if w[j] != 0:
                tic = _mp_spear(X[te, j], y[te])
                if np.isfinite(tic):
                    stab_n[j] += 1
                    stab_hit[j] += np.sign(tic) == np.sign(w[j])
        folds.append(dict(start=str(idx[t])[:10], w=[round(float(x), 4) for x in w]))
    ok = np.isfinite(pred) & np.isfinite(y) & np.isfinite(r)
    m = dict(kind=kind, n_oos=int(ok.sum()), valid=False)
    if ok.sum() < 250:
        return m, qwf
    p, yy, rr, d = pred[ok], y[ok], r[ok], dd[ok]
    m['oos_start'] = str(np.asarray(idx)[ok][0])[:10]
    m['oos_ic'] = round(_mp_spear(p, yy), 3)
    edges = [float(x) for x in np.quantile(p, [0.2, 0.4, 0.6, 0.8])]
    q = np.searchsorted(edges, p, side='right')
    tbl = []
    for g in range(5):
        mm = q == g
        _sel = np.zeros(len(ok), bool)
        _sel[np.where(ok)[0][mm]] = True
        tbl.append(dict(n=int(mm.sum()), ret=round(float(rr[mm].mean()), 2), up=round(float((rr[mm] > 0).mean() * 100), 1),
                        dd5=round(float((d[mm] <= -5).mean() * 100), 1), mdd=round(float(d[mm].mean()), 2),
                        **{f'ret{h}': _ext_mean(h, _sel) for h in MP_EXT_H}))
    key = 'ret' if kind == 'ret' else 'mdd'      # 報酬模型看平均報酬、風險模型看平均最大跌幅，都要由差到好
    m['mono'] = round(_mp_spear(np.arange(5, dtype=float), np.array([x[key] for x in tbl]), 3), 2)
    m['quint'], m['edges'] = tbl, edges
    m['valid'] = bool(m['oos_ic'] >= 0.05 and m['mono'] >= 0.7)
    wf, icf = _mp_weights(X, y, np.arange(0, n - MP_EMB))
    if fixed is not None:
        wf = fixed
    m['fixed'] = fixed is not None
    m['w'] = [round(float(x), 4) for x in wf]
    m['ic'] = [None if not np.isfinite(x) else round(float(x), 3) for x in icf]
    m['stab'] = [None if not stab_n[j] else round(float(stab_hit[j] / stab_n[j] * 100)) for j in range(k)]
    m['nf'] = [int(x) for x in stab_n]
    m['folds'] = folds
    return m, qwf


def mp_walkforward(F, c, market):
    """F：特徵（index＝日期）；c：指數收盤 → 報告＋評分卡（報酬模型＋風險模型，dict 可直接存成 JSON）"""
    cols = list(F.columns)
    raw = F.values.astype(float)
    X = np.column_stack([_mp_pct_expanding(raw[:, j]) for j in range(len(cols))])
    r, dd = mp_targets(c)
    n = len(r)
    rep = dict(market=market, built=_ds(dt.date.today()), start=str(F.index[0])[:10], end=str(F.index[-1])[:10], cols=cols)
    pri = np.array([float(MP_RISK_PRIOR.get(c_, 0)) for c_ in cols])
    rep['models'], qw = {}, {}
    for kd, _, _ in MP_MODELS:
        _MP_EXT.clear()
        _MP_EXT.update({h: mp_ret_h(c, h) for h in MP_EXT_H})
        rep['models'][kd], qw[kd] = _mp_model(X, (r if kd == 'ret' else dd), r, dd, n, F.index, kd, fixed=(pri if kd == 'risk' and pri.any() else None))
    mr = rep['models']['ret']
    rep['n_oos'] = mr['n_oos']
    if mr['n_oos'] < 250:
        rep['msg'] = f"樣本外天數只有 {mr['n_oos']} 天（需要 ≥250），歷史資料太短，無法驗證"
        return rep
    ok = np.isfinite(r) & (np.arange(n) >= MP_WARM)
    rep['oos_start'] = mr['oos_start']
    rep['base'] = dict(ret=round(float(r[ok].mean()), 2), up=round(float((r[ok] > 0).mean() * 100), 1),
                       dd5=round(float((dd[ok] <= -5).mean() * 100), 1), mdd=round(float(dd[ok].mean()), 2))
    rep['base'].update({f'ret{h}': _ext_mean(h, ok) for h in MP_EXT_H})
    mp_simulate(rep, F, c, qw)
    rep['valid'] = rep.get('pick') is not None
    rep['ref'] = [[round(float(v), 4) for v in np.sort(raw[:, j][np.isfinite(raw[:, j])])] for j in range(len(cols))]
    rep['w'] = True   # 舊欄位相容：有評分卡
    try:   # 2026-11-04 訊號燈門檻回測
        rep['heat'] = heat_backtest(cols, raw, X, r, dd)
    except Exception as ex_:  # noqa
        rep['heat'] = dict(err=str(ex_)[:150])
    try:   # 2026-11-05 回撤預警成績單
        rep['ddcard'] = dd_scorecard(cols, raw, X, c, qw.get('risk'))
    except Exception as ex_:  # noqa
        rep['ddcard'] = dict(err=str(ex_)[:150])
    rep['now'] = mp_reading(rep, {cols[j]: raw[-1, j] for j in range(len(cols))}, str(F.index[-1])[:10], below60=_below60(c), below60h=_b60hs(c))
    try:   # 2026-11-05 近60日回撤訊號紀錄
        rep['ddhist'] = mp_dd_history(rep, F, c)
    except Exception:  # noqa
        rep['ddhist'] = None
    return rep


def _mp_metrics(pos, rd, mask):
    p = np.where(np.isfinite(pos), pos, 1.0)[mask]
    d = rd[mask] * p
    if len(d) < 250:
        return None
    eq = np.cumprod(1 + d)
    yrs = len(d) / 252
    sd = d.std(ddof=1)
    cagr = eq[-1] ** (1 / yrs) - 1
    mdd = float((eq / np.maximum.accumulate(eq) - 1).min())
    return dict(cagr=round(cagr * 100, 2), vol=round(sd * math.sqrt(252) * 100, 2), mdd=round(mdd * 100, 2),
                sharpe=round(float(d.mean() / sd * math.sqrt(252)) if sd > 0 else 0.0, 2),
                calmar=round(cagr / abs(mdd), 2) if mdd < 0 else None, avgpos=round(float(p.mean() * 100)))


def mp_simulate(rep, F, c, qw):
    """持股策略模擬（樣本外每天依當天收盤後的分級決定隔天持股，空手部位報酬算 0）：
    兩個模型 × 兩種持股對照表、波動率目標法（持股＝過去波動率中位數÷目前波動率，30～100%）、永遠滿倉。
    夏普值比永遠滿倉高 ≥0.05 且最大回撤較小的方式中，取夏普值最高的當建議；都沒有就不調整持股"""
    cv = c.values.astype(float)
    n = len(cv)
    rd = np.full(n, np.nan)
    rd[:-1] = cv[1:] / cv[:-1] - 1
    mask = (np.arange(n) >= MP_WARM) & np.isfinite(rd)
    rows = []
    bh = _mp_metrics(np.ones(n), rd, mask)
    if not bh:
        return
    rows.append(dict(name='永遠滿倉（對照）', kind='bh', **bh))
    for kd, nm, _ in MP_MODELS:
        q = qw.get(kd)
        m = rep['models'].get(kd) or {}
        if q is None or not m.get('quint'):
            continue
        for sn, sch in MP_SCHEMES.items():
            pos = np.where(q >= 0, np.array(sch + [100])[np.clip(q, 0, 4)] / 100.0, np.nan)
            mt = _mp_metrics(pos, rd, mask)
            if mt:
                rows.append(dict(name=f'{nm}・{sn}', kind='model', model=kd, scheme=sn, pos=sch, valid=bool(m.get('valid')), **mt))
    if '60日波動率%' in F.columns:
        v = F['60日波動率%'].values.astype(float)
        med = pd.Series(v).expanding(min_periods=MP_MIN_HIST).median().values
        pos = np.clip(med / v, 0.3, 1.0)
        mt = _mp_metrics(pos, rd, mask)
        if mt:
            rows.append(dict(name=MP_VT_NAME, kind='vt', valid=True, **mt))
        rep['vt_med'] = float(np.nanmedian(v))
    rep['sim'] = rows
    cand = [x for x in rows if x['kind'] != 'bh' and x.get('valid') and x['sharpe'] >= bh['sharpe'] + 0.05 and x['mdd'] > bh['mdd']]
    best = max(cand, key=lambda x: x['sharpe']) if cand else None
    rep['pick'] = None if not best else {k_: best.get(k_) for k_ in ('name', 'kind', 'model', 'scheme', 'pos', 'sharpe', 'mdd', 'cagr')}


def _mp_read_model(m, pcts):
    if not m.get('w'):
        return None
    z = sum(w * (pc - 0.5) for w, pc in zip(m['w'], pcts) if pc is not None)
    tot = sum(abs(w) for w in m['w'])
    s = z / tot * 2 if tot else 0.0
    q = int(np.searchsorted(m['edges'], s, side='right'))
    qt = m['quint'][q]
    det = sorted([dict(i=j, contrib=round(w * (pc - 0.5), 4)) for j, (w, pc) in enumerate(zip(m['w'], pcts)) if pc is not None and w],
                 key=lambda x: -abs(x['contrib']))
    return dict(score=round(s, 3), q=q + 1, ret=qt['ret'], up=qt['up'], dd5=qt['dd5'], mdd=qt['mdd'], valid=m['valid'], oos_ic=m['oos_ic'], top=det[:3])


# 2026-11-04 持股策略偏好（美股大盤回測：控制回撤 年化5.7%/回撤−12%；平衡 9.8%/−21%；永遠滿倉 12.1%/−34%）
MP_PREFS = ['報酬優先（滿倉＋回撤減碼；預設）', '平衡（波動率目標）', '控制回撤（評分卡自動挑選）']   # 2026-11-05 預設改報酬優先   # 2026-11-04 逆向加碼回測較差（夏普0.66＜滿倉0.75、回撤−27%）已移除，模擬表保留對照


def get_mp_pref():
    try:
        import streamlit as _st
        v = _st.session_state.get('mp_pref')
        return v if v in MP_PREFS else MP_PREFS[0]
    except Exception:  # noqa
        return MP_PREFS[0]


def mp_reading(sc, vals, asof, below60=None, below60h=None):
    """2026-11-05：外層加上 🛡️ 回撤風險（3個回撤訊號亮幾個）；評分卡驗證過的減碼規則成立時，平衡／控制回撤的建議持股再扣"""
    pr = _mp_reading0(sc, vals, asof)
    if not pr:
        return pr
    try:
        rk = (pr.get('models') or {}).get('risk')
        P = {d['name']: d['pct'] for d in pr['det']}
        V = {d['name']: d['val'] for d in pr['det']}
        ctx = dict(q0=(rk['q'] - 1) if rk else None, below60=below60,
                   pct=lambda nm: (P.get(nm) / 100 if P.get(nm) is not None else None), val=lambda nm: V.get(nm))
        L = dd_sig_on(ctx)
        k = sum(on for _, on in L)
        dc = sc.get('ddcard') if isinstance(sc.get('ddcard'), dict) else {}
        lv = next((r for r in dc.get('rows') or [] if r.get('grp') == '🛡️ 回撤風險' and r['name'].startswith(dd_level(k))), None)
        ap = dd_apply_for(dc)
        _n = (ap.get('n') or 1) if (ap and ap.get('ov') == 'b60half') else 1
        _bh = below60h.get(str(_n), below60) if isinstance(below60h, dict) else (below60h if below60h is not None else below60)
        pr['dd'] = dict(k=k, level=dd_level(k), on=[nm for nm, o in L if o], all=[nm for nm, _ in L], below60=below60, below60h=_bh,
                        stat=lv and dict(precA=lv.get('precA'), liftA=lv.get('liftA'), precB=lv.get('precB'), liftB=lv.get('liftB')), apply=ap)
        if ap and dd_apply_hit(ap, pr['dd']) and pr.get('pos') is not None:
            c_ = dd_cut_amount(ap, pr['pos'])
            pr['dd']['cut'] = c_
            pr['pos'] = max(0, pr['pos'] - c_)
    except Exception:  # noqa
        pass
    return pr


DD_HIST_N = 60   # 2026-11-05 近60個交易日回撤訊號亮燈紀錄


def mp_dd_history(sc, F, c, n=DD_HIST_N):
    """近 n 個交易日，每天用評分卡算一次讀數 → 各回撤訊號是否亮、警示燈、建議持股（目前選的偏好）。
    百分位用評分卡的完整歷史分布（跟每天批次分析看到的讀數一樣），不是當時為止的分布"""
    if not sc or not sc.get('models') or F is None or not len(F):
        return None
    cv = np.asarray(c.values if hasattr(c, 'values') else c, dtype=float)
    out = []
    for i in range(max(0, len(F) - n), len(F)):
        try:
            pr = mp_reading(sc, {nm: (F[nm].iloc[i] if nm in F.columns else None) for nm in sc['cols']}, str(F.index[i])[:10],
                            below60=_below60(cv[:i + 1]), below60h=_b60hs(cv[:i + 1]))
        except Exception:  # noqa
            continue
        d = (pr or {}).get('dd') or {}
        h = heat_lights(pr)
        rk = ((pr or {}).get('models') or {}).get('risk') or {}
        out.append(dict(date=str(F.index[i])[:10], close=round(float(cv[i]), 2), k=d.get('k'), level=d.get('level'),
                        on=d.get('on') or [], all=d.get('all') or [], warn=False,
                        q=rk.get('q'), pos=(pr or {}).get('pos'), cut=d.get('cut'), b60h=d.get('below60h')))
    return out


def nm_b(x):
    return '跌破60日線' in x.get('on', [])


def dd_history_frame(hist):
    if not hist:
        return None
    alls = hist[-1]['all']
    rows = []
    prev = None
    for x in hist[::-1]:   # 最新在上面
        o = {'日期': x['date'], 'SPY': x['close'], '回撤風險': f"{ {'低': '🟢', '中': '🟡', '高': '🔴'}.get(x['level'], '')}{x['level'] or ''} {x['k']}/{len(alls)}"}
        for nm in alls:
            o[nm] = '🔴' if nm in x['on'] else '⚪'
        o['風險模型級別'] = '' if x['q'] is None else str(x['q'])
        o['建議持股%'] = str(x['pos']) if x['pos'] is not None else '—（溫度計規則）'
        o['60日線狀態'] = ('線下' if nm_b(x) else ('站回確認中' if x.get('b60h') else '線上'))
        o['減碼'] = f"−{x['cut']}%" if x.get('cut') else ''
        rows.append(o)
    df = pd.DataFrame(rows)
    # 每個訊號「最近一次由暗轉亮」的日期；整段都亮著＝60日前就已亮
    first = {}
    for nm in alls:
        prev, last = None, None
        for x in hist:
            on = nm in x['on']
            if on and prev is False:
                last = x['date']
            prev = on
        if last:
            first[nm] = last
        elif hist and nm in hist[-1]['on']:
            first[nm] = f"{DD_HIST_N}日前已亮"
    return df, first


def _b60hs(c):
    return {str(n_): _below60h(c, n_) for n_ in DD_B60_NS}


def _below60h(c, n=None):
    """近 n（預設3）個交易日只要有一天收在60日線下就算「還在線下」＝要連 n 天站回才恢復"""
    n = n or 1
    v = np.asarray(c.values if hasattr(c, 'values') else c, dtype=float)
    v = v[np.isfinite(v)]
    if len(v) < 60 + n - 1:
        return _below60(v)
    return any(v[-1 - j] < v[-60 - j:len(v) - j].mean() for j in range(n))


def _below60(c):
    v = np.asarray(c.values if hasattr(c, 'values') else c, dtype=float)
    v = v[np.isfinite(v)]
    return bool(v[-1] < v[-60:].mean()) if len(v) >= 60 else None


def _mp_reading0(sc, vals, asof):
    """用評分卡算「今天」：各指標在完整歷史的百分位 → 報酬模型／風險模型各自第幾級 → 建議持股（有效的模型取平均）"""
    if not sc or not sc.get('models'):
        return None
    pcts, det = [], []
    for j, nm in enumerate(sc['cols']):
        v, ref = vals.get(nm), sc['ref'][j]
        pc = (bisect.bisect_left(ref, v) / len(ref)) if (v is not None and np.isfinite(v) and len(ref) >= MP_MIN_HIST) else None
        pcts.append(pc)
        det.append(dict(name=nm, val=None if v is None or not np.isfinite(v) else round(float(v), 2), pct=None if pc is None else round(pc * 100)))
    rd = {kd: _mp_read_model(sc['models'][kd], pcts) for kd, _, _ in MP_MODELS if sc['models'].get(kd)}
    pk, pos = sc.get('pick'), None
    pref = get_mp_pref()
    if pref.startswith('報酬優先'):
        return dict(asof=asof, models=rd, pos=100, valid=True, pick='報酬優先：平時滿倉（回撤規則依評分卡減碼）', det=det)
    if pref.startswith('平衡') and sc.get('vt_med'):
        vn = vals.get('60日波動率%')
        if vn is not None and np.isfinite(vn) and vn > 0:
            return dict(asof=asof, models=rd, pos=int(round(min(1.0, max(0.3, sc['vt_med'] / vn)) * 100 / 5) * 5), valid=True,
                        pick='平衡：' + MP_VT_NAME, det=det)
    if pref.startswith('逆向') and rd.get('risk') and (sc['models'].get('risk') or {}).get('valid'):
        _nm = '逆向（80/65/50/40/30%）'
        return dict(asof=asof, models=rd, pos=MP_SCHEMES[_nm][rd['risk']['q'] - 1], valid=True, pick='逆向加碼：風險模型・' + _nm, det=det)
    if pk and pk.get('kind') == 'model' and rd.get(pk['model']):
        pos = pk['pos'][rd[pk['model']]['q'] - 1]
    elif pk and pk.get('kind') == 'vt' and sc.get('vt_med'):
        vn = vals.get('60日波動率%')
        if vn is not None and np.isfinite(vn) and vn > 0:
            pos = int(round(min(1.0, max(0.3, sc['vt_med'] / vn)) * 100 / 5) * 5)
    return dict(asof=asof, models=rd, pos=pos, valid=pos is not None, pick=pk['name'] if pk else None, det=det)


def mp_build(token, years, log=None):
    H = mp_fetch(token, years, log)
    F, c = mp_features(H)
    return mp_walkforward(F, c, MP_MARKET)


def _json_default(o):
    if isinstance(o, (np.integer,)):
        return int(o)
    if isinstance(o, (np.floating,)):
        return None if not np.isfinite(o) else float(o)
    if isinstance(o, (np.bool_,)):
        return bool(o)
    if isinstance(o, np.ndarray):
        return o.tolist()
    return str(o)


MP_SAVE_ERR = {'err': None}


def mp_save(rep):
    """2026-11-05：numpy 型別自動轉換；失敗原因記在 MP_SAVE_ERR 讓畫面顯示（以前失敗會靜默，看起來像「建不起來」）"""
    try:
        txt = json.dumps(rep, ensure_ascii=False, default=_json_default)
        with open(MP_FILE, 'w', encoding='utf-8') as f:
            f.write(txt)
        MP_SAVE_ERR['err'] = None
        return True
    except Exception as ex:  # noqa
        MP_SAVE_ERR['err'] = str(ex)[:200]
        return False


def mp_load():
    try:
        with open(MP_FILE, 'r', encoding='utf-8') as f:
            return json.load(f)
    except Exception:  # noqa
        return None


def mp_live(token, sc):
    """批次分析時：抓近約1.7年的大盤指標，算今天的評分卡讀數（每批只算一次）"""
    if not sc or not sc.get('models'):
        return None
    try:
        F, c = mp_features(mp_fetch(token, 1.7))
        pr = mp_reading(sc, {nm: (F[nm].iloc[-1] if nm in F.columns else None) for nm in sc['cols']}, str(F.index[-1])[:10], below60=_below60(c), below60h=_b60hs(c))
        try:   # 2026-11-05 近60日回撤訊號紀錄（批次分析時用最新資料重算）
            if pr is not None:
                pr['hist'] = mp_dd_history(sc, F, c)
        except Exception:  # noqa
            pass
        return pr
    except Exception as ex:  # noqa
        return dict(err=str(ex)[:150])


def mp_guide_text(pred, ps0):
    """大盤指引的建議持股行（評分卡持股策略模擬勝過永遠滿倉時）"""
    rk = pred['models'].get('risk') or {}
    return (f"・**建議持股 {pred['pos']}%（依大盤預測評分卡持股策略：{pred.get('pick')}；目前風險模型第 {rk.get('q', '--')}/5 級）**　"
            + (f"風險模型：未來20日期間跌≥5% 機率 {rk['dd5']:.0f}%、平均最大跌幅 {rk['mdd']:.1f}%" if rk else '')
            + f"（原本溫度計＋K線規則為 {ps0 if ps0 is not None else '--'}%）"
            + '　📌 這是**大盤部位（SPY／VOO 等 ETF）**的建議；**因子選股 20 檔維持 100%**（回測：滿倉年化約29%，減碼規則都少賺、回撤只少一點）')


def mp_panel_line(pr):
    if not pr:
        return None
    if pr.get('err'):
        return f"🔮 大盤預測評分卡：今天讀數抓取失敗（{pr.get('err')}）"
    parts = []
    for kd, nm, _ in MP_MODELS:
        x = pr['models'].get(kd)
        if not x:
            continue
        tag = f"✅IC {x['oos_ic']:+.2f}" if x['valid'] else f"⚠️未通過 IC {x['oos_ic']:+.2f}"
        parts.append(f"{nm} **第 {x['q']}/5 級**（{tag}；樣本外歷史：未來20日平均 {x['ret']:+.2f}%、跌≥5% 機率 {x['dd5']:.0f}%）")
    return (f"🔮 大盤預測評分卡（{pr['asof']}）：" + '　｜　'.join(parts)
            + (f"　→ 持股策略：{pr['pick']}" if pr.get('pick') else '　→ 持股策略模擬沒有比永遠滿倉更好的方式，建議持股維持原規則'))


# ── 2026-11-23 📈 大盤指標歷史下載：給離線回測測試哪些外部指標能提早預警（信用利差、殖利率曲線、銅金比、廣度、風險偏好、就業）──
MKT_IND_SYMS = [('SPY', 'S&P500'), ('RSP', '等權S&P500'), ('QQQ', 'Nasdaq100'), ('IWM', '小型股'), ('^VIX', 'VIX'), ('^VIX3M', 'VIX 3個月'),
                ('HYG', '高收益債'), ('JNK', '高收益債2'), ('LQD', '投資級公司債'), ('IEF', '7-10年公債'), ('TLT', '20年公債'), ('SHY', '1-3年公債'),
                ('XLY', '非必需消費'), ('XLP', '必需消費'), ('XLK', '科技'), ('SMH', '半導體'), ('XLF', '金融'), ('XLU', '公用事業'),
                ('UUP', '美元'), ('GLD', '黃金ETF'), ('CPER', '銅ETF'), ('GCUSD', '黃金期貨'), ('HGUSD', '銅期貨'), ('CLUSD', '原油期貨')]
MKT_IND_ECON = ('initialClaims', 'unemploymentRate', 'federalFunds', 'consumerSentiment', 'smoothedUSRecessionProbabilities', 'CPI')


def mkt_ind_export(token, years, prog=None):
    """回傳 (csv.gz bytes, 摘要文字)。長格式：date, series, value；經濟數據的 date 是資料所屬期間（不是公布日），回測時要自己往後遞延"""
    start = dt.date.today() - dt.timedelta(days=int(years * 365.25))
    rows, ok, bad = [], [], []
    tot = len(MKT_IND_SYMS) + 1 + len(MKT_IND_ECON)
    for k, (sym, nm) in enumerate(MKT_IND_SYMS):
        if prog:
            prog(k / tot, f'{sym} {nm}')
        try:
            for r in fetch_price(sym, token, start=start):
                rows.append((r['date'], sym, r['close']))
            ok.append(sym)
        except Exception as ex:  # noqa
            bad.append(f'{sym}（{str(ex)[:40]}）')
    if prog:
        prog(len(MKT_IND_SYMS) / tot, '公債殖利率')
    d0, n0 = start, len(rows)
    try:
        while d0 <= dt.date.today():
            d1 = min(dt.date.today(), d0 + dt.timedelta(days=89))
            j = fmp_get('/treasury-rates', {'from': _ds(d0), 'to': _ds(d1)}, token)
            for x in (j if isinstance(j, list) else []):
                for col in ('month3', 'year2', 'year10', 'year30'):
                    v = _mpf(x.get(col))
                    if v is not None and x.get('date'):
                        rows.append((str(x['date'])[:10], 'UST_' + col, v))
            d0 = d1 + dt.timedelta(days=1)
        ok.append('公債殖利率') if len(rows) > n0 else bad.append('公債殖利率（無資料）')
    except Exception as ex:  # noqa
        bad.append(f'公債殖利率（{str(ex)[:40]}）')
    for k, nm in enumerate(MKT_IND_ECON):
        if prog:
            prog((len(MKT_IND_SYMS) + 1 + k) / tot, nm)
        try:
            j = fmp_get('/economic-indicators', {'name': nm, 'from': _ds(start), 'to': _ds(dt.date.today())}, token)
            n1 = 0
            for x in (j if isinstance(j, list) else []):
                v = _mpf(x.get('value'))
                if v is not None and x.get('date'):
                    rows.append((str(x['date'])[:10], 'ECO_' + nm, v)); n1 += 1
            ok.append(nm) if n1 else bad.append(f'{nm}（無資料）')
        except Exception as ex:  # noqa
            bad.append(f'{nm}（{str(ex)[:40]}）')
    if prog:
        prog(1.0, '完成')
    df = pd.DataFrame(rows, columns=['date', 'series', 'value']).drop_duplicates(['date', 'series']).sort_values(['series', 'date'])
    import gzip
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode='wb') as gz:
        gz.write(df.to_csv(index=False).encode('utf-8'))
    msg = f'成功 {len(ok)} 項、共 {len(df):,} 筆' + (f'；抓不到：{"、".join(bad)}' if bad else '')
    return buf.getvalue(), msg


# ── 2026-11-23 🚨 外部風險燈（只提醒）：7 項外部指標各自在過去3年最危險的 20% → 亮燈 ──
#   2008–2026 兩段驗證方向一致；SPY 還在200日線上、≥4燈時，之後60日內跌≥10% 機率約 2～3 倍，但拿來減碼不會降低回撤，所以只提醒
RISK_LIGHTS = [('投資級債轉弱', ('LQD', 'IEF'), -1), ('高收益債轉弱', ('HYG', 'IEF'), -1), ('非必需消費轉弱', ('XLY', 'XLP'), -1),
               ('半導體轉弱', ('SMH', 'SPY'), -1), ('公用事業轉強', ('XLU', 'SPY'), 1), ('美元轉強', ('UUP', None), 1), ('銅金比轉弱', ('CPER', 'GLD'), -1)]
RISK_LIGHT_SYMS = ('SPY', 'LQD', 'IEF', 'HYG', 'XLY', 'XLP', 'SMH', 'XLU', 'UUP', 'CPER', 'GLD')


def risk_lights_calc(H):
    """H={代號: [(date, close)...]} → dict(n=亮燈數, of=可算項數, on=[亮的名稱], spy200=SPY距200日線%, asof)"""
    base = sorted(d for d, _ in H.get('SPY') or [])
    if len(base) < 600:
        return dict(err='SPY 歷史資料不足')
    ser = {}
    for k, rows in H.items():
        m = dict(rows); last, out = None, []
        for d in base:
            last = m.get(d, last); out.append(last)
        ser[k] = np.array([np.nan if v is None else v for v in out], dtype=float)
    on, ok = [], 0
    for nm, (a, b), sgn in RISK_LIGHTS:
        if a not in ser or (b and b not in ser):
            continue
        r = ser[a] / ser[b] if b else ser[a]
        ch = r[60:] / r[:-60] - 1
        ch = ch[np.isfinite(ch)] * sgn
        if len(ch) < 500:
            continue
        hist = ch[-757:-1]
        ok += 1
        if (hist < ch[-1]).mean() >= 0.8:
            on.append(nm)
    sp = ser['SPY']
    sm = ser.get('SMH')
    smh200 = (sm[-1] / np.nanmean(sm[-200:]) - 1) * 100 if sm is not None and np.isfinite(sm[-1]) else None
    return dict(n=len(on), of=ok, on=on, spy200=(sp[-1] / np.nanmean(sp[-200:]) - 1) * 100, asof=base[-1], smh200=smh200)


def risk_lights_fetch(token):
    H = {}
    for sym in RISK_LIGHT_SYMS:
        try:
            H[sym] = [(r['date'], r['close']) for r in fetch_price(sym, token, 1400)]
        except Exception:  # noqa
            pass
    return risk_lights_calc(H)


SEMI_LEAD_NOTE = ('歷史上（SPY 仍在200日線上時）之後60日內跌≥10% 機率 2008–16 31%、2017–26 59%（平常 8～11%），'
                  'SPY 60日平均 −2.6%；2015、2018、2025、2026 比 SPY 跌破200日線早 9～29 天')


def semi_lead_text(R):
    """2026-11-29 🔻 半導體領跌警戒：SMH 跌破200日線、但 SPY 還在200日線上（只提醒）"""
    if not R or R.get('err') or R.get('smh200') is None:
        return None
    if R['smh200'] < 0 and R['spy200'] > 0:
        return (f"🔻 **半導體領跌警戒**：SMH 距200日線 {R['smh200']:+.1f}%、SPY 仍在線上 {R['spy200']:+.1f}% → {SEMI_LEAD_NOTE}"
                "（只提醒，因子選股照常）")
    return f"🔻 半導體領跌警戒：未觸發（SMH 距200日線 {R['smh200']:+.1f}%、SPY {R['spy200']:+.1f}%）"


def risk_lights_text(R):
    if not R or R.get('err'):
        return f"🚨 外部風險燈：無法計算（{(R or {}).get('err', '未取得')}）"
    up = R['spy200'] > 0
    warn = up and R['n'] >= 4
    return (f"🚨 外部風險燈 **{R['n']}/{R['of']}**（{R['asof']}）" + (f"：{'、'.join(R['on'])}" if R['on'] else '') +
            f"　｜　SPY 距200日線 {R['spy200']:+.1f}%　→　" +
            ('⚠️ **多頭中亮≥4燈：之後60日急跌機率約 2～3 倍，先別加碼、別追高**（只提醒，照常換股）' if warn else
             ('已跌破200日線：燈多半是跌勢本身造成，不再是提前預警；VIX>25 時歷史上之後報酬反而較好' if not up else '正常')))


# ── 2026-11-28 📐 SPY 趨勢×波動狀態（只提醒）：200日線上下 × 20日實現波動是否在近3年前40% ──
#   回測 2008–2026（兩段一致）：多頭＋低波動 60日內跌≥10% 約 6～9%（最穩）；空頭＋高波動 之後60日報酬最高（約+5%）但急跌風險也高
SPY_STATE_TXT = {
    '多頭＋低波動': ('🟢', '最穩：歷史上60日內跌≥10% 約 6～9%、60日上漲機率約 75%'),
    '多頭＋高波動': ('🟡', '震盪：60日內跌≥10% 約 15%，報酬仍正常'),
    '空頭＋低波動': ('🟠', '緩跌：樣本少、兩段結果不一致（2008 年最危險），保守看待'),
    '空頭＋高波動': ('🔵', '恐慌區：之後60日報酬歷史最高（約 +5%），但60日內再跌≥10% 機率 6～33%；適合分批承接、不重押'),
}


def spy_trend_vol(closes):
    c = [float(x) for x in closes if x]
    if len(c) < 600:
        return None
    a = np.array(c)
    r = a[1:] / a[:-1] - 1
    vol = np.array([r[i - 20:i].std() for i in range(20, len(r) + 1)]) * math.sqrt(252)
    hist = vol[-757:-1]
    pct = float((hist < vol[-1]).mean())
    ma200 = a[-200:].mean()
    up, hv = a[-1] > ma200, pct > 0.6
    lab = ('多頭' if up else '空頭') + '＋' + ('高波動' if hv else '低波動')
    slope = (ma200 / a[-220:-20].mean() - 1) * 100   # 2026-12-06 200日線 20 日斜率（%）：配置建議的保險用
    return dict(label=lab, d200=(a[-1] / ma200 - 1) * 100, vol=vol[-1] * 100, pct=pct * 100, slope200=slope)


def spy_trend_vol_text(x):
    if not x:
        return '📐 SPY 趨勢×波動：資料不足'
    ic, txt = SPY_STATE_TXT.get(x['label'], ('', ''))
    return (f"📐 SPY 趨勢×波動：{ic} **{x['label']}**（距200日線 {x['d200']:+.1f}%、20日實現波動 {x['vol']:.0f}%＝近3年第 {x['pct']:.0f} 百分位）→ {txt}"
            "（只提醒，因子選股照常 100%）")


# ════════════════════════════════════════════════════════════════════
# 2026-12-02 🧪 選擇權訊號回測（Polygon.io／Massive API）
#   研究依據：買賣權隱含波動率差 CPIV（Cremers & Weinbaum 2010，高→之後報酬較高）、
#            偏斜 Skew＝價外賣權IV−價平買權IV（Xing, Zhang & Zhao 2010，偏斜越陡→之後越弱）
#   做法：每 N 個交易日取一次，選距到期約30天的到期日，價平買權／價平賣權／約92%價外賣權，用收盤價反推 IV；
#        標的股價用 FMP「未還原分割」收盤（履約價是當時的價格），未來報酬用 FMP 還原股價
#   Polygon 方案歷史長度：Basic／Starter 2年、Developer 4年、Advanced 全部（2014-06 起）；Basic 每分鐘只能 5 次，實際要付費方案
# ════════════════════════════════════════════════════════════════════
PG_BASES = ('https://api.polygon.io', 'https://api.massive.com')   # Polygon 已改名 Massive；舊網址連不上時改用新網址
OPT_R = 0.04
_PG_RATE = {'per_min': 0, 'lock': threading.Lock(), 'next': 0.0}   # per_min=0 表示不限速（付費方案）


def _pg_throttle():
    pm = _PG_RATE['per_min']
    if not pm:
        return
    with _PG_RATE['lock']:
        now = time.time()
        wait = _PG_RATE['next'] - now
        _PG_RATE['next'] = max(now, _PG_RATE['next']) + 60.0 / pm
    if wait > 0:
        time.sleep(wait)


def pg_get(path, params, key, tries=6):
    """2026-12-02b：錯誤訊息講清楚原因（429＝超過每分鐘次數、401/403＝Key 或方案不含）；全部執行緒共用限速"""
    params = dict(params or {}, apiKey=key)
    last, n429 = None, 0
    for i in range(tries):
        for base in PG_BASES:
            url = path.replace(PG_BASES[0], base) if path.startswith('http') else base + path
            _pg_throttle()
            try:
                r = requests.get(url, params=params, timeout=(10, 40))
            except Exception as ex:  # noqa  連線問題 → 換另一個網址
                last = RuntimeError(f'Polygon 連線失敗（{type(ex).__name__}）')
                continue
            try:
                j = r.json()
            except Exception:  # noqa
                j = {}
            msg = j.get('message') or j.get('error') or j.get('status') or ''
            if r.status_code == 429:
                n429 += 1
                _OPT_SKIP['被限速等待(429)'] = _OPT_SKIP.get('被限速等待(429)', 0) + 1
                last = RuntimeError(f'Polygon 超過每分鐘次數上限（429）：{msg}。免費 Basic 方案每分鐘只能 5 次，請在上方「方案」選「免費 Basic」')
                time.sleep(15 * min(n429, 4))
                break
            if r.status_code in (401, 403):
                raise RuntimeError(f"Polygon 拒絕（{r.status_code}）：{msg or 'Key 錯誤，或你的方案不含這項資料'}")
            if r.status_code >= 400:
                last = RuntimeError(f'Polygon HTTP {r.status_code}：{msg}')
                time.sleep(2 * (i + 1))
                break
            return j
    raise last or RuntimeError('Polygon 連線失敗')


def pg_contracts(under, as_of, exp_from, exp_to, k_lo, k_hi, key):
    """某天（as_of）存在的選擇權合約：到期日介於 exp_from～exp_to、履約價介於 k_lo～k_hi
    2026-12-02c：已到期合約要加 expired=true；有的方案「expired＋as_of」一起用會回空 → 依序改用其他組合；到期區間跨今天時兩種都查"""
    base = {'underlying_ticker': under, 'expiration_date.gte': exp_from, 'expiration_date.lte': exp_to,
            'strike_price.gte': round(k_lo, 2), 'strike_price.lte': round(k_hi, 2), 'limit': 1000}
    today = dt.date.today().isoformat()
    tries = []
    if exp_from < today:   # 有已到期的
        tries += [dict(base, expired='true', as_of=as_of), dict(base, expired='true')]
    if exp_to >= today:    # 有還沒到期的
        tries += [dict(base, as_of=as_of), dict(base)]
    seen, out = set(), []
    for p in tries:
        j = pg_get('/v3/reference/options/contracts', p, key)
        got = []
        for _ in range(10):
            got += j.get('results') or []
            nxt = j.get('next_url')
            if not nxt:
                break
            j = pg_get(nxt, {}, key)
        for c in got:
            t = c.get('ticker')
            if t and t not in seen and c.get('strike_price') and c.get('expiration_date') and c.get('contract_type') in ('call', 'put'):
                seen.add(t)
                out.append(dict(t=t, k=float(c['strike_price']), exp=c['expiration_date'], typ=c['contract_type']))
        if got and p.get('expired') == 'true' and 'as_of' in p:
            tries = [x for x in tries if not (x.get('expired') == 'true' and 'as_of' not in x)]   # 已成功就不用再查一次
    return out


def pg_opt_bars(opt_ticker, d_from, d_to, key):
    """選擇權日K → {日期: (收盤, 成交量)}；adjusted=false（履約價與權利金都是當時的數字）"""
    j = pg_get(f'/v2/aggs/ticker/{opt_ticker}/range/1/day/{d_from}/{d_to}', {'adjusted': 'false', 'limit': 5000}, key)
    out = {}
    for r in j.get('results') or []:
        try:
            d = dt.datetime.utcfromtimestamp(r['t'] / 1000).date().isoformat()
            out[d] = (float(r['c']), float(r.get('v') or 0))
        except Exception:  # noqa
            pass
    return out


def _bs_price(S, K, T, sig, typ, r=OPT_R):
    from math import log, sqrt, exp, erf
    N = lambda x: 0.5 * (1 + erf(x / sqrt(2)))   # noqa
    d1 = (log(S / K) + (r + sig * sig / 2) * T) / (sig * sqrt(T))
    d2 = d1 - sig * sqrt(T)
    if typ == 'call':
        return S * N(d1) - K * exp(-r * T) * N(d2)
    return K * exp(-r * T) * N(-d2) - S * N(-d1)


def bs_iv(price, S, K, T, typ, r=OPT_R):
    """用權利金反推隱含波動率（二分法）；權利金低於內含價值或資料不合理回 None"""
    try:
        if not (price and S and K and T) or price <= 0 or T <= 0:
            return None
        intrinsic = max(0.0, (S - K * math.exp(-r * T)) if typ == 'call' else (K * math.exp(-r * T) - S))
        if price <= intrinsic + 1e-6:
            return None
        lo, hi = 0.01, 5.0
        if _bs_price(S, K, T, hi, typ, r) < price:
            return None
        for _ in range(60):
            m = (lo + hi) / 2
            if _bs_price(S, K, T, m, typ, r) > price:
                hi = m
            else:
                lo = m
        return (lo + hi) / 2
    except Exception:  # noqa
        return None


def opt_signals_one(sid, fmp_token, pg_key, years, step, dte_target=30, only_dates=None):
    """單一股票：每 step 個交易日算一次選擇權訊號 → [dict]
    only_dates：{日期: 因子排名}（2026-12-03 因子前N名模式：只在這檔股票進入因子前N名的那幾天取樣）"""
    end = dt.date.today()
    start = end - dt.timedelta(days=int(years * 365) + 5)
    if only_dates:
        start = min(start, dt.date.fromisoformat(min(only_dates)) - dt.timedelta(days=5))
    adj = fetch_price(sid, fmp_token, start=start - dt.timedelta(days=10))
    raw = fetch_price_raw_map(sid, fmp_token, start - dt.timedelta(days=10), end)
    if not raw:
        raise ValueError('FMP 抓不到未還原分割股價（non-split-adjusted）')
    dates = [r['date'] for r in adj if r['date'] >= start.isoformat()]
    if not dates:
        return []
    closes = {r['date']: r['close'] for r in adj}
    idx = {d: i for i, d in enumerate(r['date'] for r in adj)}
    alld = [r['date'] for r in adj]
    bars_cache, out, prev = {}, [], {}
    samp = [x for x in dates if x in only_dates] if only_dates else dates[::step]
    for d in samp:
        S = (raw.get(d) or (None,))[0]
        if not S:
            _OPT_SKIP['無股價'] = _OPT_SKIP.get('無股價', 0) + 1
            continue
        d0 = dt.date.fromisoformat(d)
        try:
            cons = pg_contracts(sid, d, (d0 + dt.timedelta(days=dte_target - 12)).isoformat(),
                                (d0 + dt.timedelta(days=dte_target + 25)).isoformat(), S * 0.82, S * 1.12, pg_key)
        except RuntimeError:
            raise
        except Exception:  # noqa
            continue
        if not cons:
            _OPT_SKIP['無合約'] = _OPT_SKIP.get('無合約', 0) + 1
            continue
        # 2026-12-04：優先用「月選擇權」（每月第3個週五，流動性最好），沒有才用最接近30天的週選擇權
        _ex_all = sorted({c['exp'] for c in cons}, key=lambda e: abs((dt.date.fromisoformat(e) - d0).days - dte_target))
        _monthly = [e for e in _ex_all if dt.date.fromisoformat(e).weekday() == 4 and 15 <= dt.date.fromisoformat(e).day <= 21]
        exp = (_monthly or _ex_all)[0]
        T = (dt.date.fromisoformat(exp) - d0).days / 365
        calls = [c for c in cons if c['exp'] == exp and c['typ'] == 'call']
        puts = [c for c in cons if c['exp'] == exp and c['typ'] == 'put']
        if not calls or not puts:
            continue

        def _px(c):
            """這張合約在 d 當天的收盤與量；日K沒有就查單日開收盤"""
            if c['t'] not in bars_cache:
                try:
                    bars_cache[c['t']] = pg_opt_bars(c['t'], d, exp, pg_key)
                except RuntimeError:
                    raise
                except Exception:  # noqa
                    bars_cache[c['t']] = {}
            px_, vol_ = bars_cache[c['t']].get(d, (None, 0))
            if px_ is None:
                try:
                    oc = pg_get(f"/v1/open-close/{c['t']}/{d}", {'adjusted': 'false'}, pg_key)
                    if oc.get('close'):
                        px_, vol_ = float(oc['close']), float(oc.get('volume') or 0)
                        bars_cache[c['t']][d] = (px_, vol_)
                        _OPT_SKIP['單日補抓成功'] = _OPT_SKIP.get('單日補抓成功', 0) + 1
                except RuntimeError as ex:
                    if 'Polygon 拒絕' in str(ex):
                        raise
                except Exception:  # noqa
                    pass
            return px_, vol_, len(bars_cache[c['t']])
        # 價平：依離現價遠近試前3個履約價，買權和賣權都有成交的那個優先（冷門履約價當天常沒成交）
        cmap = {c['k']: c for c in calls}
        pmap = {c['k']: c for c in puts}
        ks = sorted(set(cmap) & set(pmap), key=lambda k: abs(k - S))[:3] or sorted(cmap, key=lambda k: abs(k - S))[:1]
        pick = None
        for k_ in ks:
            rc = _px(cmap[k_]) if k_ in cmap else (None, 0, 0)
            rp = _px(pmap[k_]) if k_ in pmap else (None, 0, 0)
            if pick is None or (rc[0] and rp[0] and not (pick[1][0] and pick[2][0])):
                pick = (k_, rc, rp)
            if rc[0] and rp[0]:
                break
        k_atm, rc, rp = pick
        if not (rc[0] and rp[0]) and len(ks) > 1:
            _OPT_SKIP['價平換履約價仍缺'] = _OPT_SKIP.get('價平換履約價仍缺', 0) + 1
        ro, k_otm = (None, 0, 0), None
        for c in sorted(puts, key=lambda c: abs(c['k'] - 0.92 * S))[:3]:
            ro, k_otm = _px(c), c['k']
            if ro[0]:
                break
        rec = dict(evalDate=d, stockId=sid, S=S, dte=round(T * 365), exp=exp, K_atm=k_atm, K_otm=k_otm)
        if only_dates:
            rec['factorRank'] = only_dates.get(d)
        for nm, kk, r_ in (('C', k_atm, rc), ('P', k_atm, rp), ('Potm', k_otm, ro)):
            rec[f'nb{nm}'] = r_[2]
            rec[f'px{nm}'], rec[f'vol{nm}'] = r_[0], r_[1]
            rec[f'iv{nm}'] = bs_iv(r_[0], S, kk, T, 'call' if nm == 'C' else 'put') if r_[0] else None
        if not rec['ivC'] and not rec['ivP']:
            _OPT_SKIP['無權利金'] = _OPT_SKIP.get('無權利金', 0) + 1
        if rec['ivC'] and rec['ivP']:
            rec['cpiv'] = rec['ivC'] - rec['ivP']
            rec['ivAtm'] = (rec['ivC'] + rec['ivP']) / 2
        if rec['ivC'] and rec.get('ivPotm') and k_otm and abs(k_otm / S - 0.92) < 0.06:
            rec['skew'] = rec['ivPotm'] - rec['ivC']
        if rec['volC']:
            rec['pcVolAtm'] = (rec['volP'] or 0) / rec['volC']
        for k in ('cpiv', 'skew', 'ivAtm'):   # 跟上一次取樣比的變化
            if rec.get(k) is not None and prev.get(k) is not None:
                rec[f'd_{k}'] = rec[k] - prev[k]
        prev = {k: rec.get(k) for k in ('cpiv', 'skew', 'ivAtm')}
        i = idx[d]
        for h in (5, 10, 20):
            rec[f'ret{h}d'] = (closes[alld[i + h]] / closes[d] - 1) * 100 if i + h < len(alld) else None
        out.append(rec)
    return out


OPT_CKPT_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'opt_ckpt_us.csv.gz')   # 2026-12-02d 選擇權回測伺服器端進度


def opt_ckpt_save(df, done, params):
    """存伺服器進度（csv.gz＋meta），回傳 gz bytes 給下載按鈕"""
    import gzip
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode='wb') as gz:
        gz.write(df.to_csv(index=False).encode('utf-8'))
    data = buf.getvalue()
    try:
        with open(OPT_CKPT_FILE, 'wb') as fh:
            fh.write(data)
        with open(OPT_CKPT_FILE + '.meta', 'w', encoding='utf-8') as fh:
            json.dump(dict(params, time=dt.datetime.now().strftime('%m/%d %H:%M'), done=sorted(done), n_done=len(done), n_rec=len(df)), fh)
    except Exception:  # noqa
        pass
    return data


def opt_ckpt_meta():
    try:
        if os.path.exists(OPT_CKPT_FILE):
            with open(OPT_CKPT_FILE + '.meta', 'r', encoding='utf-8') as fh:
                m = json.load(fh)
            return m if m.get('n_rec') or m.get('n_done') else None   # 2026-12-03 空的進度不用顯示
    except Exception:  # noqa
        pass
    return None


def _read_first(path):
    try:
        with open(path) as fh:
            return fh.read().strip()
    except Exception:  # noqa
        return None


def storage_capacity_report(target_mb=200):
    """2026-12-02d 伺服器容量測試：磁碟剩餘、記憶體上限／目前用量、實際寫入速度；估算可存的選擇權紀錄筆數"""
    import shutil
    lines = []
    app_dir = os.path.dirname(os.path.abspath(__file__))
    for nm, pth in (('App 資料夾', app_dir), ('/tmp', '/tmp')):
        try:
            u = shutil.disk_usage(pth)
            lines.append(f'- 💽 {nm}：總共 {u.total / 1e9:.1f} GB、剩 **{u.free / 1e9:.1f} GB**')
        except Exception as ex:  # noqa
            lines.append(f'- 💽 {nm}：無法讀取（{ex}）')
    mem = {}
    for ln in (_read_first('/proc/meminfo') or '').splitlines():
        k, _, v = ln.partition(':')
        if k in ('MemTotal', 'MemAvailable'):
            mem[k] = int(v.split()[0]) * 1024
    lim = _read_first('/sys/fs/cgroup/memory.max') or _read_first('/sys/fs/cgroup/memory/memory.limit_in_bytes')
    lim = int(lim) if lim and lim.isdigit() and int(lim) < 1 << 60 else None
    used_cg = _read_first('/sys/fs/cgroup/memory.current') or _read_first('/sys/fs/cgroup/memory/memory.usage_in_bytes')
    rss = None
    for ln in (_read_first('/proc/self/status') or '').splitlines():
        if ln.startswith('VmRSS:'):
            rss = int(ln.split()[1]) * 1024
    cap = lim or mem.get('MemTotal')
    lines.append(f"- 🧠 記憶體上限：**{(cap or 0) / 1e9:.2f} GB**（{'容器限制' if lim else '整台機器'}）；"
                 f"App 目前用 {(int(used_cg) if used_cg and used_cg.isdigit() else rss or 0) / 1e9:.2f} GB；機器可用 {mem.get('MemAvailable', 0) / 1e9:.2f} GB")
    # 實際寫入測試
    test = os.path.join(app_dir, '_cap_test.bin')
    chunk = os.urandom(1 << 20)
    written, t0, err = 0, time.time(), None
    try:
        with open(test, 'wb') as fh:
            for _ in range(int(target_mb)):
                fh.write(chunk)
                written += 1
            fh.flush()
            os.fsync(fh.fileno())
    except Exception as ex:  # noqa
        err = ex
    dt_w = max(1e-6, time.time() - t0)
    try:
        os.remove(test)
    except Exception:  # noqa
        pass
    lines.append(f"- ✍️ 實際寫入 {written} MB（{written / dt_w:.0f} MB/秒）" + (f'，**在 {written} MB 時失敗**：{err}' if err else '，成功並已刪除'))
    # 估算：一筆選擇權紀錄約 26 欄
    rnd = np.random.default_rng(0)
    n_s = 5000
    sample = pd.DataFrame({'evalDate': pd.date_range('2020-01-01', periods=n_s).strftime('%Y-%m-%d'),
                           'stockId': rnd.choice(['AAPL', 'MSFT', 'NVDA', 'AMZN', 'META'], n_s), 'exp': '2026-01-30'})
    for c in ('S', 'K_atm', 'K_otm', 'pxC', 'pxP', 'pxPotm', 'ivC', 'ivP', 'ivPotm', 'cpiv', 'ivAtm', 'skew', 'pcVolAtm',
              'ret5d', 'ret10d', 'ret20d', 'd_cpiv', 'd_skew', 'd_ivAtm'):
        sample[c] = rnd.normal(0, 1, n_s)
    for c in ('dte', 'volC', 'volP', 'volPotm'):
        sample[c] = rnd.integers(0, 50000, n_s)
    import gzip
    b_csv = len(sample.to_csv(index=False).encode()) / n_s
    b_gz = len(gzip.compress(sample.to_csv(index=False).encode())) / n_s
    b_mem = sample.memory_usage(deep=True).sum() / n_s
    free_mem = (cap or 0) - (int(used_cg) if used_cg and used_cg.isdigit() else rss or 0)
    lines.append(f'- 📏 每筆選擇權紀錄：記憶體約 {b_mem:.0f} bytes、CSV 約 {b_csv:.0f} bytes、壓縮後約 {b_gz:.0f} bytes')
    if free_mem > 0:
        lines.append(f'- 📦 估計還能放：記憶體約 **{free_mem * 0.5 / b_mem / 1e6:.1f} 百萬筆**（保留一半給程式本身）；'
                     f'下載進度檔 100 萬筆約 {1e6 * b_gz / 1e6:.0f} MB')
    lines.append('- 參考：40 檔×2年×每5日 ≈ 4,000 筆；500 檔×4年×每5日 ≈ 10 萬筆，都遠低於上限。'
                 'Streamlit Cloud 重開機會清掉伺服器上的檔案，長時間回測要靠「💾 下載進度檔」')
    return '\n'.join(lines)


_OPT_SKIP = {}


# ════════════════════════════════════════════════════════════════════
# 2026-12-04 🧭 選擇權風險體檢（改寫自 options_probability.py）：用 Massive 選擇權快照算每檔的
#   30天預期區間、大跌機率、偏斜；只提醒、不影響因子選股（回測：偏斜／IV差方向對但 t≈1.6～1.9，且多數中小型股選擇權太少）
# ════════════════════════════════════════════════════════════════════
def _ncdf(x):
    x = np.asarray(x, float)
    return 0.5 * (1 + np.vectorize(math.erf)(x / math.sqrt(2)))


def _bs_call_v(S, K, T, r, sig):
    sq = sig * math.sqrt(T)
    d1 = (np.log(S / K) + (r + 0.5 * sig ** 2) * T) / sq
    return S * _ncdf(d1) - K * math.exp(-r * T) * _ncdf(d1 - sq)


def optrisk_chain(ticker, key, days=30):
    today = dt.date.today()
    p = {'expiration_date.gte': (today + dt.timedelta(days=5)).isoformat(),
         'expiration_date.lte': (today + dt.timedelta(days=int(days * 1.6) + 30)).isoformat(), 'limit': 250}
    j = pg_get(f'/v3/snapshot/options/{ticker.upper()}', p, key)
    out = []
    for _ in range(40):
        out += j.get('results') or []
        if not j.get('next_url'):
            break
        j = pg_get(j['next_url'], {}, key)
    return out


def optrisk_one(ticker, key, S_hint=None, days=30, r=OPT_R, max_spread=0.5, min_oi=10):
    """回傳 dict：S, ivAtm, lo/hi（16%／84% 分位）, pDrop15, pTouchDrop15, skew（90%價位IV−價平IV）, n, exps；失敗回 dict(err=...)"""
    chain = optrisk_chain(ticker, key, days)
    if not chain:
        return dict(err='沒有選擇權')
    S = None
    for o in chain:
        p_ = (o.get('underlying_asset') or {}).get('price')
        if p_:
            S = float(p_)
            break
    S = S or S_hint
    if not S:
        return dict(err='取不到現價')
    today = dt.date.today()
    rows = []
    for o in chain:
        d = o.get('details') or {}
        q = o.get('last_quote') or {}
        try:
            K, exp, cp = float(d['strike_price']), dt.date.fromisoformat(d['expiration_date']), d['contract_type']
        except Exception:  # noqa
            continue
        bid, ask = q.get('bid') or 0, q.get('ask') or 0
        if bid <= 0 or ask <= 0 or ask < bid or (ask - bid) / ((bid + ask) / 2) > max_spread:
            continue
        if (o.get('open_interest') or 0) < min_oi:
            continue
        if (cp == 'call' and K < S) or (cp == 'put' and K > S):
            continue
        T = max((exp - today).days, 0.5) / 365
        iv = o.get('implied_volatility')
        if not iv or iv <= 0 or iv > 5:
            iv = bs_iv((bid + ask) / 2, S, K, T, cp, r)
        if iv:
            rows.append((exp, T, math.log(K / S), float(iv)))
    if not rows:
        return dict(err='合約價差太大／未平倉太少')
    df = pd.DataFrame(rows, columns=['exp', 'T', 'k', 'iv'])
    smiles = []
    for exp, g in df.groupby('exp'):
        T = g['T'].iloc[0]
        atm = g.loc[g.k.abs().idxmin(), 'iv']
        g = g[g.k.abs() <= 3 * atm * math.sqrt(T) + 0.05]
        if len(g) < 6:
            continue
        coef = np.polyfit(g.k, g.iv, 2 if len(g) >= 8 else 1, w=1.0 / (0.02 + g.k.abs()))
        smiles.append((T, coef, g.k.min(), g.k.max()))
    if not smiles:
        return dict(err='每個到期日的可用合約都太少')
    smiles.sort(key=lambda x: x[0])

    def iv_one(sm, k):
        return np.clip(np.polyval(sm[1], np.clip(k, sm[2], sm[3])), 0.01, 5.0)

    def iv_at(k, T):
        k = np.asarray(k, float)
        if T <= smiles[0][0]:
            return iv_one(smiles[0], k)
        if T >= smiles[-1][0]:
            return iv_one(smiles[-1], k)
        for a, b in zip(smiles[:-1], smiles[1:]):
            if a[0] <= T <= b[0]:
                wa, wb = iv_one(a, k) ** 2 * a[0], iv_one(b, k) ** 2 * b[0]
                return np.sqrt(np.maximum(wa + (wb - wa) * (T - a[0]) / (b[0] - a[0]), 1e-8) / T)
        return iv_one(smiles[-1], k)
    T = days / 365
    sig0 = float(iv_at(0.0, T))
    span = max(5 * sig0 * math.sqrt(T), 0.15)
    K = S * np.exp(np.linspace(-span, span, 800))
    C = _bs_call_v(S, K, T, r, iv_at(np.log(K / S), T))
    sf = np.minimum.accumulate(np.clip(-math.exp(r * T) * np.gradient(C, K), 0, 1))
    cdf = 1 - sf
    qt = lambda q: float(np.interp(q, cdf, K))   # noqa
    H = S * 0.85
    p_drop = 1 - float(np.interp(H, K, sf))
    sh = float(iv_at(math.log(0.85), T))
    nu, b, st_ = r - 0.5 * sh ** 2, math.log(0.85), sh * math.sqrt(T)
    touch = float(_ncdf((b - nu * T) / st_) + math.exp(2 * nu * b / sh ** 2) * _ncdf((b + nu * T) / st_))
    bs_end = 1 - float(_ncdf((math.log(S / H) + (r - sh ** 2 / 2) * T) / st_))
    if bs_end > 1e-9:
        touch = min(1.0, max(p_drop, touch * p_drop / bs_end))
    return dict(S=S, ivAtm=sig0, lo=qt(0.16), hi=qt(0.84), pDrop15=p_drop, pTouch15=touch,
                skew=float(iv_at(math.log(0.9), T)) - sig0, n=len(df), exps=len(smiles))


def optrisk_table(tickers, key, prices=None, days=30, workers=4):
    from concurrent.futures import ThreadPoolExecutor
    prices = prices or {}

    def job(t):
        try:
            return t, optrisk_one(t, key, prices.get(t), days)
        except Exception as ex:  # noqa
            return t, dict(err=str(ex)[:80])
    with ThreadPoolExecutor(max_workers=workers) as ex_:
        res = list(ex_.map(job, tickers))
    ok = [r for _, r in res if not r.get('err')]
    sk = sorted(r['skew'] for r in ok)
    sk_cut = sk[int(len(sk) * 0.75)] if len(sk) >= 4 else None
    rows = []
    for t, r in res:
        if r.get('err'):
            rows.append({'股票': t, '提醒': '— 無足夠選擇權（' + r['err'] + '）'})
            continue
        flags = []
        if r['pDrop15'] >= 0.20:
            flags.append('⚠️大波動（30天跌≥15%機率≥20%）')
        if sk_cut is not None and r['skew'] >= sk_cut and r['skew'] > 0.03:
            flags.append('🐻選擇權偏空（偏斜最陡的1/4）')
        rows.append({'股票': t, '現價': round(r['S'], 2), '30天價平IV%': round(r['ivAtm'] * 100, 1),
                     '30天68%區間': f"{r['lo']:,.1f}～{r['hi']:,.1f}", '區間幅度%': f"−{(1 - r['lo'] / r['S']) * 100:.0f}／+{(r['hi'] / r['S'] - 1) * 100:.0f}",
                     '30天後跌≥15%機率': f"{r['pDrop15'] * 100:.0f}%", '30天內曾跌到−15%機率': f"{r['pTouch15'] * 100:.0f}%",
                     '偏斜(90%價位IV−價平)': f"{r['skew'] * 100:+.1f}pt", '提醒': '　'.join(flags) or '—', '合約數': r['n']})
    return pd.DataFrame(rows)


def opt_factor_plan(files, topn, rb, years, notes=None):
    """2026-12-03 從上傳的美股回測檔算因子排名（半年動能＋低應計，各取百分位平均；排除追高組合不做）→ {股票: {換股日: 排名}}
    2026-12-03d：檔案缺欄位不再當掉 —— 沒有 rs6_1 的檔案略過；沒有 accr（回測沒勾 💎 財報品質）就只用半年動能，並在 notes 記錄"""
    notes = notes if notes is not None else []
    L = []
    for f in files:
        try:
            x = pd.read_csv(io.BytesIO(f.getvalue()), compression='gzip' if f.name.endswith('.gz') else None,
                            usecols=lambda c: c in ('evalDate', 'stockId', 'rs6_1', 'accr'))
        except Exception as ex:  # noqa
            notes.append(f'{f.name}：讀取失敗（{str(ex)[:60]}）')
            continue
        if 'rs6_1' not in x.columns or 'evalDate' not in x.columns:
            notes.append(f'{f.name}：沒有半年動能欄位（rs6_1），略過')
            continue
        if 'accr' not in x.columns or x['accr'].notna().mean() < 0.3:
            notes.append(f'{f.name}：沒有應計比率（回測沒勾「💎 財報品質」），這個檔只用半年動能排名')
            x['accr'] = np.nan
        L.append(x)
    if not L:
        return None
    B = pd.concat(L).drop_duplicates(['evalDate', 'stockId']).dropna(subset=['rs6_1'])
    B = B[B.evalDate >= (dt.date.today() - dt.timedelta(days=int(years * 365))).isoformat()]
    if B.empty:
        notes.append(f'回測檔的日期都早於 {years} 年前（超過 Polygon 方案的歷史範圍）')
        return None
    ds = sorted(B.evalDate.unique())[::rb]
    B = B[B.evalDate.isin(ds)].copy()
    p_rs = B.groupby('evalDate').rs6_1.rank(pct=True)
    p_ac = (-B.accr).groupby(B.evalDate).rank(pct=True)
    B['f'] = np.where(p_ac.notna(), (p_rs + p_ac) / 2, p_rs)
    B['r'] = B.groupby('evalDate').f.rank(ascending=False, method='first')
    B = B[B.r <= topn]
    plan = {}
    for sid, d, r in zip(B.stockId.astype(str), B.evalDate, B.r):
        plan.setdefault(sid, {})[d] = int(r)
    return plan


OPT_SIGNALS = [('cpiv', '買賣權IV差（買權−賣權）', +1), ('skew', '偏斜（價外賣權IV−價平買權IV）', -1), ('ivAtm', '價平IV', 0),
               ('d_cpiv', 'IV差變化', +1), ('d_skew', '偏斜變化', -1), ('d_ivAtm', '價平IV變化', 0), ('pcVolAtm', '價平P/C成交量比', -1)]


def opt_analyze(df, min_n=15):
    """每個取樣日橫斷面排序：前20%－後20% 的未來超額報酬（相對當天全部樣本平均）；t 值用各日差值計算；另外分前後兩半看穩不穩"""
    rows = []
    df = df.copy()
    for h in (5, 10, 20):
        df[f'x{h}'] = df[f'ret{h}d'] - df.groupby('evalDate')[f'ret{h}d'].transform('mean')
    dates = sorted(df.evalDate.unique())
    mid = dates[len(dates) // 2] if dates else ''
    for k, nm, exp_sign in OPT_SIGNALS:
        if k not in df:
            continue
        res = {'訊號': nm, '研究預期': {1: '高→漲', -1: '高→跌', 0: '—'}[exp_sign]}
        for h in (5, 20):
            diffs = []
            for d, g in df.dropna(subset=[k, f'x{h}']).groupby('evalDate'):
                if len(g) < min_n:
                    continue
                q = g[k].rank(pct=True)
                diffs.append((d, g.loc[q >= 0.8, f'x{h}'].mean() - g.loc[q <= 0.2, f'x{h}'].mean()))
            s = pd.Series({d: v for d, v in diffs}).dropna()
            if len(s) < 5:
                continue
            t = s.mean() / (s.std() / math.sqrt(len(s))) if s.std() > 0 else None
            res[f'{h}日 高組−低組%'] = round(s.mean(), 2)
            res[f'{h}日 t值'] = round(t, 2) if t is not None else None
            res[f'{h}日 前半'] = round(s[s.index < mid].mean(), 2)
            res[f'{h}日 後半'] = round(s[s.index >= mid].mean(), 2)
            res['取樣日數'] = len(s)
        rows.append(res)
    return pd.DataFrame(rows)


def render_options_bt(st, ss, K):
    st.markdown('#### 🧪 選擇權訊號回測（Polygon.io／Massive）')
    st.caption('用歷史選擇權權利金反推隱含波動率，測「買賣權IV差」「偏斜」「價平IV」與它們的變化，能不能預測股價之後 5／10／20 天的表現。'
               '需要側欄填 Polygon API Key；方案歷史長度：Basic／Starter 2年、Developer 4年、Advanced 全部。Basic 免費方案每分鐘只能 5 次，實際要付費方案。')
    pg_key = (ss.get('polygon_key') or '').strip()
    fmp = (ss.get('token') or '').strip()
    c1, c2, c3, c4 = st.columns(4)
    src = c1.selectbox('股票池', ['自訂代號', 'Nasdaq-100', 'SOX半導體', 'S&P 500', '因子選股前N名（上傳美股回測檔）'], key='opt_univ')
    years = c2.selectbox('回測年數', [1, 2, 3, 4], index=1, key='opt_years', help='不能超過你方案的歷史長度')
    step = c3.selectbox('每幾個交易日取樣一次', [5, 10, 20], index=0, key='opt_step')
    workers = c4.number_input('平行數', 1, 16, 6, 1, key='opt_workers')
    plan = st.radio('Polygon 方案', ['免費 Basic（每分鐘 5 次）', '付費 Starter 以上（不限次數）'], horizontal=True, key='opt_plan',
                    help='免費方案程式會自動限速成每 12 秒 1 次，跑得很慢；付費方案不限速')
    _PG_RATE['per_min'] = 5 if plan.startswith('免費') else 0
    only_plan = None
    if src.startswith('因子選股'):
        st.caption('上傳「🔬 歷史回測」下載的美股回測檔（可多選，例如第1～4段），程式用「半年動能＋低應計」算每個換股日的因子排名，'
                   '只在股票進入前 N 名的那幾天抓選擇權。回測檔的日期要落在 Polygon 方案的歷史範圍內（Starter 約 2 年）。')
        fc1, fc2, fc3 = st.columns(3)
        bt_files = fc1.file_uploader('美股回測檔（.csv.gz，可多選）', type=['gz', 'csv'], accept_multiple_files=True, key='opt_btfiles')
        topn = fc2.number_input('每次取前 N 名', 10, 200, 50, 10, key='opt_topn')
        rb = fc3.selectbox('每幾個交易日換一次（取樣）', [20, 10, 5], index=0, key='opt_rb')
        if bt_files:
            _notes = []
            only_plan = opt_factor_plan(bt_files, int(topn), int(rb), years, _notes)
            ss['_opt_plan'] = only_plan
            for _n in _notes:
                st.warning('⚠️ ' + _n)
        only_plan = only_plan or ss.get('_opt_plan')
        univ = sorted(only_plan) if only_plan else []
        if only_plan:
            _nd = len({d for v in only_plan.values() for d in v})
            st.caption(f'因子前 {int(topn)} 名：{_nd} 個換股日、共 {len(univ)} 檔不同股票、{sum(len(v) for v in only_plan.values()):,} 個（股票×日期）')
    elif src == '自訂代號':
        txt = st.text_area('代號（逗號或空白分隔；橫斷面排序至少要 15 檔，建議 30 檔以上）',
                           ss.get('opt_custom', 'AAPL,MSFT,NVDA,AMZN,GOOGL,META,TSLA,AVGO,AMD,NFLX,COST,JPM,V,MA,UNH,LLY,XOM,HD,PG,KO,'
                                                 'PEP,ORCL,CRM,ADBE,INTC,QCOM,MU,TXN,AMAT,LRCX,BA,CAT,GS,MS,WMT,DIS,NKE,PYPL,UBER,PLTR'), key='opt_custom')
        univ = [x.strip().upper() for x in re.split(r'[,\s]+', txt) if x.strip()]
    else:
        univ = list({'Nasdaq-100': K['NASDAQ100_LIST'], 'SOX半導體': K['SOX_LIST'], 'S&P 500': K['SP500_LIST']}[src])
    if only_plan is None and src.startswith('因子選股'):
        st.info('請先上傳美股回測檔。')
    n_s = (sum(len(v) for v in only_plan.values()) / max(1, len(only_plan))) if only_plan else len(range(0, int(years * 252), int(step)))
    _calls = int(len(univ) * n_s * 2.2)
    st.caption(f'共 {len(univ)} 檔；每檔約 {n_s} 個取樣日 → Polygon 約 {_calls:,} 次、FMP 約 {len(univ) * 2} 次。'
               + (f'免費方案每分鐘 5 次 → 約需 {_calls / 5 / 60:.1f} 小時（Streamlit 長時間沒動作可能中斷，建議先 1 檔、1 年、每 20 天取樣試跑）。'
                  if _PG_RATE['per_min'] else '付費方案不限次數，大約每 1,000 次 1～3 分鐘。'))
    # ── 2026-12-02d 分段＋自動存進度＋接續 ──
    cs1, cs2, cs3 = st.columns(3)
    seg_n = cs1.number_input('每段檔數', 1, 600, 10, 1, key='opt_segn', help='每跑完一段就自動存進度（伺服器＋可下載），App 中斷時從進度檔接續')
    n_seg = max(1, math.ceil(len(univ) / seg_n))
    seg_pick = cs2.selectbox('要跑哪幾段', ['全部（依序，已完成的自動略過）'] + [f'只跑第 {i + 1} 段（第 {i * seg_n + 1}～{min(len(univ), (i + 1) * seg_n)} 檔）' for i in range(n_seg)],
                             key='opt_segpick')
    ups = cs3.file_uploader('📂 從進度檔接續／合併（可多選）', type=['gz', 'csv'], key='opt_resume', accept_multiple_files=True)
    meta = opt_ckpt_meta()
    use_srv = False
    if meta:
        use_srv = st.checkbox(f"♻️ 接續伺服器上的進度（{meta.get('time')}，{meta.get('n_done', 0)} 檔、{meta.get('n_rec', 0):,} 筆；"
                              f"參數 {meta.get('years')} 年／每 {meta.get('step')} 日）", value=True, key='opt_use_srv')
    dl_box = st.empty()
    if st.button('🧪 開始選擇權訊號回測', key='opt_run', disabled=not (pg_key and fmp)):
        # 先載入既有進度
        prev, done = [], set()
        if use_srv and meta:
            try:
                if meta.get('n_rec'):
                    prev.append(pd.read_csv(OPT_CKPT_FILE))
                done |= set(meta.get('done') or [])
            except Exception as ex:  # noqa
                st.warning(f'伺服器進度讀取失敗：{ex}')
        for f in ups or []:
            try:
                try:
                    x = pd.read_csv(io.BytesIO(f.getvalue()), compression='gzip' if f.name.endswith('.gz') else None)
                except pd.errors.EmptyDataError:
                    continue   # 空的進度檔
                prev.append(x)
                done |= set(x.stockId.astype(str))
            except Exception as ex:  # noqa
                st.warning(f'{f.name} 讀取失敗：{ex}')
        old = pd.concat(prev, ignore_index=True).drop_duplicates(['evalDate', 'stockId']) if prev else pd.DataFrame()
        if len(old) and meta and use_srv and (meta.get('years') != years or meta.get('step') != int(step)):
            st.warning('⚠️ 這次的年數／取樣間隔跟進度檔不同，會直接合併（分析仍可用，但取樣密度不一致）')
        if seg_pick.startswith('全部'):
            todo = [x for x in univ if x not in done]
        else:
            k = int(re.search(r'第 (\d+) 段', seg_pick).group(1)) - 1
            todo = [x for x in univ[k * seg_n:(k + 1) * seg_n] if x not in done]
        st.info(f'先前進度：{len(done)} 檔（{len(old):,} 筆），這次略過；這次要跑 {len(todo)} 檔')
        live = st.empty()
        recs, errs, prog = [], [], st.progress(0.0)
        stop = {'fatal': None}

        def job(s):
            if stop['fatal']:
                return s, [], None
            try:
                return s, opt_signals_one(s, fmp, pg_key, years, int(step), only_dates=(only_plan or {}).get(s)), None
            except RuntimeError as ex:   # Key／方案問題 → 停止
                if 'Polygon 拒絕' in str(ex) or '429' in str(ex):
                    stop['fatal'] = str(ex)
                return s, [], str(ex)[:120]
            except Exception as ex:  # noqa
                return s, [], str(ex)[:120]
        from concurrent.futures import ThreadPoolExecutor, as_completed
        n_ok = 0
        for b0 in range(0, len(todo), int(seg_n)):
            batch = todo[b0:b0 + int(seg_n)]
            with ThreadPoolExecutor(max_workers=int(workers)) as ex_:
                futs = [ex_.submit(job, s) for s in batch]
                for f in as_completed(futs):
                    s_, r, e = f.result()
                    recs += r
                    n_ok += 1
                    if e:
                        errs.append(f'{s_}：{e}')
                    elif not stop['fatal']:
                        done.add(s_)
                    prog.progress(n_ok / max(1, len(todo)), text=f'🧪 已處理 {n_ok}/{len(todo)} 檔（最新：{s_}，{len(r)} 筆）　這次共取得 {len(recs):,} 筆')
                    _sk = '、'.join(f"{k} {v} {'次' if '429' in k else '天'}" for k, v in _OPT_SKIP.items())
                    live.caption(f"狀態：{_sk or '正常'}　｜　失敗 {len(errs)} 檔" + (f"（最新：{errs[-1]}）" if errs else '')
                                 + ('　｜　⛔ ' + stop['fatal'] if stop['fatal'] else ''))
            # 每段結束：存伺服器＋更新下載按鈕
            allf = pd.concat([old, pd.DataFrame(recs)], ignore_index=True) if recs else old
            data = opt_ckpt_save(allf, done, dict(years=years, step=int(step), univ=len(univ)))
            dl_box.download_button(f'💾 下載進度檔（{len(done)}/{len(univ)} 檔、{len(allf):,} 筆，{len(data) / 1e6:.1f} MB）', data,
                                   file_name=f'選擇權訊號進度_{len(done)}of{len(univ)}_{dt.date.today()}.csv.gz', mime='application/gzip',
                                   key=f'opt_ckdl_{b0}', on_click='ignore')
            if stop['fatal']:
                break
        if stop['fatal']:
            st.error('❌ ' + stop['fatal'] + '（已完成的部分有存進度，修正後勾「接續」再按開始）')
        if _OPT_SKIP.get('無合約'):
            st.warning(f"⚠️ 有 {_OPT_SKIP['無合約']} 個取樣日查不到選擇權合約（可能超過方案的歷史長度，或方案不含已到期合約）")
        if _OPT_SKIP.get('無權利金'):
            st.warning(f"⚠️ 有 {_OPT_SKIP['無權利金']} 個取樣日查得到合約但沒有權利金成交資料（方案可能不含選擇權日K）")
        _OPT_SKIP.clear()
        allf = pd.concat([old, pd.DataFrame(recs)], ignore_index=True) if recs else old
        ss['_opt_df'] = allf if len(allf) else None
        ss['_opt_errs'] = errs
    with st.expander('🧰 測試伺服器儲存容量／記憶體', expanded=False):
        st.caption('看這台 Streamlit 伺服器的磁碟空間、記憶體上限，並實際寫入測試檔（寫完立刻刪除），估算選擇權紀錄最多能存多少筆。')
        tgt = st.selectbox('實際寫入測試大小', [50, 200, 500, 1000], index=1, key='opt_cap_mb', format_func=lambda x: f'{x} MB')
        if st.button('🧰 開始測試', key='opt_cap_run'):
            st.markdown(storage_capacity_report(tgt))
    if not pg_key:
        st.info('側欄「Polygon（Massive）API Key」填入後才能執行。')
    df = ss.get('_opt_df')
    if ss.get('_opt_errs'):
        with st.expander(f"⚠️ {len(ss['_opt_errs'])} 檔失敗"):
            st.write(ss['_opt_errs'][:50])
    if df is not None and len(df):
        ok = df.get('cpiv', pd.Series(dtype=float)).notna().mean() * 100
        st.success(f'取得 {len(df):,} 筆（{df.stockId.nunique()} 檔、{df.evalDate.min()}～{df.evalDate.max()}），IV 差可算的比例 {ok:.0f}%')
        res = opt_analyze(df, min_n=8 if 'factorRank' in df.columns else 15)
        if len(res):
            st.markdown('**結果：每個取樣日依訊號排序，前20% 減後20% 的未來超額報酬**（t 值絕對值 ≥2 且前後兩半同方向才算有效）')
            st.dataframe(res, use_container_width=True, hide_index=True)
        else:
            st.warning('樣本太少：每個取樣日要至少 15 檔有資料才能排序。')
        import gzip
        buf = io.BytesIO()
        with gzip.GzipFile(fileobj=buf, mode='wb') as gz:
            gz.write(df.to_csv(index=False).encode('utf-8'))
        st.download_button('💾 下載選擇權訊號原始紀錄（.csv.gz，給 Claude 分析）', buf.getvalue(),
                           file_name=f'選擇權訊號回測_{dt.date.today()}.csv.gz', mime='application/gzip', key='opt_dl', on_click='ignore')


def render_market_pred(st, ss, K):

    st.subheader('🔮 大盤預測評分卡（walk-forward 樣本外驗證）')
    st.caption('用 10 年以上的大盤層級指標（' + MP_DESC + '），每半年只用「當時以前」的資料重算各指標權重，預測下半年。'
               '同時建兩個模型：**報酬模型**從資料學各指標權重、預測未來20日報酬；**風險模型**不學權重，依市場常識固定方向（波動率、VIX 高、跌破長期均線＝風險高）'
               '預測未來20日期間最大跌幅（波動有群聚性，通常比報酬好預測），walk-forward 只用來驗證。'
               '模型樣本外有效（IC≥0.05、五級表現由差到好單調）才可用；再做持股策略模擬（積極／溫和兩種對照表、波動率目標法），'
               '夏普值勝過永遠滿倉且回撤較小的方式才拿來當建議持股，否則維持原本的溫度計＋K線規則。每次批次分析會多抓約' + MP_LIVE_COST + '的大盤資料。')
    st.radio('持股策略偏好（批次分析的建議持股用這個）', MP_PREFS, key='mp_pref', horizontal=True,
             help='2026-11-05 美股大盤回測（2009-12 起樣本外）：報酬優先（預設）＝平時滿倉（年化約12.1%、回撤約−34%、夏普0.76），加上評分卡挑出的回撤減碼規則（SPY跌破60日線減半或回撤訊號≥2個減20%，回撤約可降到−29%以內，以重建時的模擬為準）；平衡＝波動率目標（年化約9.7%、回撤約−21%、平均持股90%）；控制回撤＝評分卡自動挑選（風險模型・積極：年化約5.7%、回撤約−12%）。美股長期向上，持股越高長期累積越多')
    c1, c2 = st.columns([1, 2])
    yrs = c1.slider('歷史年數', 8, 20, 15, key='mp_years')
    if c2.button('🔮 執行大盤預測回測', type='primary', key='run_mp'):
        tok = ss.get('token', '').strip()
        if not tok:
            st.error('請先輸入 API Key')
        else:
            try:
                with st.spinner('抓取大盤歷史資料並做樣本外驗證中…'):
                    rep = mp_build(tok, yrs)
                ss['mp_rep'] = rep
                _old = mp_load()
                if rep.get('models') and (rep.get('valid') or not (_old and _old.get('valid'))):
                    mp_save(rep)
                elif rep.get('models'):   # 2026-11-03：新評分卡沒通過驗證 → 不覆蓋上一張通過的，批次分析的建議持股才不會大跳
                    st.warning(f"⚠️ 這次重建的評分卡沒有通過驗證，**批次分析繼續使用上一張通過的評分卡**（{_old.get('built', '')} 建立）。"
                               '下方顯示的是這次重建的結果，僅供比較；要改用這張，請下載後用下方「載入」上傳。')
            except Exception as ex:  # noqa
                st.error(f'❌ 大盤預測回測失敗：{ex}')
    with st.expander('📈 下載大盤指標歷史（給 Claude 測哪些指標能提早預警）', expanded=False):
        st.caption('抓 SPY／RSP／IWM／VIX／VIX3M、信用債（HYG、LQD、IEF）、類股（XLY、XLP、SMH…）、美元、黃金、銅、原油、公債殖利率、'
                   '初領失業金／失業率／聯邦基金利率／消費者信心／衰退機率，存成一個 .csv.gz。約 30 次 API，1～2 分鐘。')
        _iy = st.slider('年數', 5, 20, 12, key='mi_years')
        if st.button('📈 開始下載', key='mi_run'):
            tok = ss.get('token', '').strip()
            if not tok:
                st.error('請先輸入 API Key')
            else:
                _pb = st.progress(0.0)
                try:
                    ss['_mi_csv'], ss['_mi_msg'] = mkt_ind_export(tok, _iy, prog=lambda f, t: _pb.progress(min(1.0, f), text=t))
                except Exception as ex:  # noqa
                    st.error(f'❌ 下載失敗：{ex}')
        if ss.get('_mi_csv'):
            st.caption(ss.get('_mi_msg', ''))
            st.download_button('💾 下載大盤指標（.csv.gz）', ss['_mi_csv'], file_name=f'美股大盤指標_{dt.date.today()}.csv.gz',
                               mime='application/gzip', key='mi_dl', on_click='ignore')
    up_ = st.file_uploader('或載入先前下載的評分卡（.json；Streamlit Cloud 重新啟動後本機檔案會消失，可用這個還原）', type=['json'], key='mp_up')
    if up_ is not None and ss.get('_mp_up_sig') != (up_.name, up_.size):
        try:
            ss['mp_rep'] = json.loads(up_.getvalue().decode('utf-8'))
            ss['_mp_up_sig'] = (up_.name, up_.size)
            if ss['mp_rep'].get('models'):
                mp_save(ss['mp_rep'])
        except Exception as ex:  # noqa
            st.error(f'評分卡檔案讀取失敗：{ex}')
    rep = ss.get('mp_rep') or mp_load()
    if not rep or not rep.get('models'):
        st.info('按「🔮 執行大盤預測回測」開始。' + ('（舊版評分卡格式，請重新執行）' if rep else ''))
        return
    st.download_button('💾 下載評分卡（.json）', json.dumps(rep, ensure_ascii=False, default=_json_default).encode('utf-8'),
                       file_name=f"大盤預測評分卡_{rep.get('market', '')}_{rep.get('built', '')}.json", key='mp_dl')
    st.markdown(f"**資料期間** {rep['start']} ～ {rep['end']}　｜　樣本外 {rep.get('oos_start', '--')} 起共 {rep['n_oos']} 天　｜　建立於 {rep['built']}")
    if rep.get('msg'):
        st.warning(rep['msg'])
        return
    b = rep['base']
    for kd, nm, tgt in MP_MODELS:
        m = rep['models'].get(kd) or {}
        if not m.get('quint'):
            continue
        st.markdown(f'#### {nm}（預測{tgt}' + ('，依市場常識固定方向、不擬合' if m.get('fixed') else '，權重每半年從資料重學') + '）')
        (st.success if m['valid'] else st.warning)(
            f"{'✅ 樣本外驗證有效' if m['valid'] else '⚠️ 樣本外驗證未通過'}：IC {m['oos_ic']:+.3f}、五級單調度 {m['mono']:+.2f}"
            + ('（需要 IC≥0.05 且單調度≥0.7）→ 不採用' if not m['valid'] else ' → 可用，持股對照表看下方「持股策略模擬」'))
        st.dataframe(pd.DataFrame([dict(級別=f'第{k + 1}級' + ('（最差）' if k == 0 else '（最好）' if k == 4 else ''), 天數=x['n'],
                                        未來20日平均報酬=x['ret'], 未來40日平均報酬=x.get('ret40'), 未來60日平均報酬=x.get('ret60'),
                                        上漲機率=x['up'], 期間跌5以上機率=x['dd5'], 平均最大跌幅=x['mdd'],
                                        建議持股=((rep['pick']['pos'][k] if rep.get('pick') and rep['pick'].get('model') == kd else '—') if m['valid'] else '不採用'))
                                   for k, x in enumerate(m['quint'])]
                                  + [dict(級別='全部（永遠持有）', 天數=rep['n_oos'], 未來20日平均報酬=b['ret'], 未來40日平均報酬=b.get('ret40'),
                                          未來60日平均報酬=b.get('ret60'), 上漲機率=b['up'],
                                          期間跌5以上機率=b['dd5'], 平均最大跌幅=b['mdd'], 建議持股='')]),
                     hide_index=True, use_container_width=True)
    if rep.get('sim'):
        st.markdown('#### 持股策略模擬（樣本外每天依當天分級決定隔天持股；分級切點只用當時以前的資料；空手報酬算 0）')
        pk = rep.get('pick')
        (st.success if pk else st.warning)(
            f"✅ 建議採用：**{pk['name']}**（夏普 {pk['sharpe']}、最大回撤 {pk['mdd']}%、年化 {pk['cagr']}%）→ 批次分析的建議持股改用這個方式" if pk else
            '⚠️ 沒有任何方式的夏普值比永遠滿倉高 0.05 以上、同時回撤較小 → 建議持股維持原本的溫度計＋K線規則')
        st.dataframe(pd.DataFrame([dict(方式=x['name'] + ('' if x.get('valid', True) else '（模型未通過）'), 年化報酬=x['cagr'], 年化波動=x['vol'], 最大回撤=x['mdd'],
                                        夏普=x['sharpe'], 卡瑪=x['calmar'], 平均持股=x['avgpos']) for x in rep['sim']]),
                     hide_index=True, use_container_width=True)
    st.markdown('**各指標有效性**（IC＝全期間百分位跟目標的等級相關；權重0＝前後兩半不同方向或 |IC|<0.03；樣本外一致率＝有給權重的各半年裡，測試期 IC 跟訓練期同方向的比例）')
    rows = []
    for j, nm in enumerate(rep['cols']):
        o = dict(指標=nm)
        for kd, mn, _ in MP_MODELS:
            m = rep['models'].get(kd) or {}
            if m.get('w'):
                o[f'{mn}IC'] = m['ic'][j]
                o[f'{mn}權重'] = m['w'][j]
                o[f'{mn}一致率'] = f"{m['stab'][j]}%（{m['nf'][j]}段）" if m['stab'][j] is not None else '—'
        rows.append(o)
    st.dataframe(pd.DataFrame(rows), hide_index=True, use_container_width=True)
    hb = rep.get('heat')
    st.markdown('**🚦 訊號燈門檻回測**（每天只用當時為止的歷史百分位判斷亮燈，看之後20日大盤表現）')
    if hb and not hb.get('err'):
        _t, _fs = heat_backtest_frames(hb)
        st.caption(_t)
        for _f in _fs:
            st.dataframe(_f, hide_index=True, use_container_width=True)
    else:
        st.caption('這張評分卡是舊版建立的，請重新按「🔮 執行大盤預測回測」' + (f"（{hb['err']}）" if hb else ''))
    ddc = rep.get('ddcard')
    st.markdown('**🛡️ 回撤預警成績單**（哪個訊號真的能提前抓到大跌：樣本外、只用當時為止的資料）')
    if ddc and not ddc.get('err'):
        _t, _f, _t2, _s = dd_scorecard_frame(ddc)
        st.caption(_t)
        st.dataframe(_f, hide_index=True, use_container_width=True)
        st.caption(_t2)
        if len(_s):
            st.dataframe(_s, hide_index=True, use_container_width=True)
    else:
        st.caption('這張評分卡是舊版建立的，請重新按「🔮 執行大盤預測回測」' + (f"（{ddc['err']}）" if ddc else ''))
    _hf = dd_history_frame(rep.get('ddhist'))
    if _hf:
        st.markdown(f'**📅 近{DD_HIST_N}個交易日回撤訊號紀錄**（建立評分卡當時；批次分析的「📋 大盤指引」下方有每天更新的版本）')
        st.caption('最近一次亮起（由暗轉亮）：' + ('、'.join(f'{k} {v}' for k, v in _hf[1].items()) or '目前都沒亮'))
        st.dataframe(_hf[0], hide_index=True, use_container_width=True, height=320)
    now = rep.get('now')
    if now:
        st.markdown(mp_panel_line(now))
        if now.get('pos') is not None:
            st.markdown(mp_guide_text(now, None).replace('（原本溫度計＋K線規則為 --%）', ''))
        st.dataframe(pd.DataFrame([dict(指標=d['name'], 目前數值=d['val'], 歷史百分位=d['pct']) for d in now['det']]),
                     hide_index=True, use_container_width=True)


TOP_MARK_N = 5   # 2026-11-01：批次分析中「最高勝率」「最高飆股率」各標示前幾名


def moon_n(by, K, live):
    """_moonBy（例如 'F12'）→ 該組合 20 日（沒有就取最大天期）樣本數"""
    try:
        if not by or not by.startswith('F'):
            return None
        st_ = combo_stats(K['BT_HOT_COMBOS'][int(by[1:]) - 1], 'F', K, live)
        n = st_.get('n') or {}
        return n.get('20') or (max(n.values()) if n else None)
    except Exception:  # noqa
        return None


def _stat20(d):
    d = d or {}
    v = d.get('20')
    if v is None:
        vals = [x for x in d.values() if x is not None]
        v = max(vals) if vals else None
    return v


def _best_stat(groups, key, K, live):
    """groups：[(代號字首, 組合清單, 命中索引), ...] → (最高值, 來源編號)"""
    best, by = None, ''
    for code, lst, idxs in groups:
        for i in idxs:
            v = _stat20(combo_stats(lst[i], code, K, live).get(key))
            if v is not None and (best is None or v > best):
                best, by = float(v), f'{code}{i + 1}'
    return best, by


def mark_top(df, n=None):
    """在 df 加「🏅標示」：最高勝率前 n 名標 🏆、最高飆股率前 n 名標 🚀（同值同名次）"""
    n = n or TOP_MARK_N
    tag = [''] * len(df)
    for col, icon in (('最高勝率%', '🏆勝率'), ('最高飆股率%', '🚀飆股')):
        if col not in df.columns:
            continue
        v = pd.to_numeric(df[col], errors='coerce')
        if v.notna().sum() == 0:
            continue
        cut = v.dropna().sort_values(ascending=False).iloc[min(n, v.notna().sum()) - 1]
        rk = v.rank(ascending=False, method='min')
        for j, (x, r_) in enumerate(zip(v, rk)):
            if pd.notna(x) and x >= cut:
                tag[j] = (tag[j] + ' ' if tag[j] else '') + f'{icon}#{int(r_)}'
    df['🏅標示'] = tag
    return df


def top_mark_lines(df, n=None):
    """批次摘要上方的「🏆 最高勝率／🚀 最高飆股率」前 n 名清單（Markdown）"""
    n = n or TOP_MARK_N
    out = []
    for col, by, icon, nm in (('最高勝率%', '_winBy', '🏆', '最高勝率（S／W 組合 20 日勝率）'), ('最高飆股率%', '_moonBy', '🚀', '最高飆股機率（F 組合 20 日漲>30% 比例）')):
        if col not in df.columns:
            continue
        d = df[pd.to_numeric(df[col], errors='coerce').notna()].sort_values(col, ascending=False).head(n)
        if len(d):
            out.append(f'**{icon} {nm}前{len(d)}名**：' + '　'.join(
                f"{r['股票']} {r['名稱']}（{r[col]:.1f}%，{r.get(by, '')}）" for _, r in d.iterrows()))
    return out


PICK_N = 20   # 2026-11-03 本月建議組合檔數


# 2026-11-09 🎯高勝率穩定：每個回測樣本20日勝率都>60%的組合（全部組合裡只有這幾組）；只標示、不改本月建議選股
STABLE_WIN_COMBOS = [
    ("F283", ["大盤跌破60日均線", "近3日向上跳空缺口", "母子懷抱(低檔)剛形成"], "勝率70%／回撤−8%（超額+5.0，2022空頭也62%）"),
    ("#2", ["爆量(≥2倍均量)", "大盤站上20日均線", "大盤跌破60日均線"], "勝率63%／回撤−8%（超額+1.3，2022空頭也60%）"),
]


def stable_win_hits(row):
    fs = row.get('_flagset') if isinstance(row, dict) else None
    if fs is None:
        return []
    return [nm for nm, c, _ in STABLE_WIN_COMBOS if all(x in fs for x in c)]


# 2026-11-09 ⚠️高回撤：本月建議用的 S／W 裡20日內平均最大回撤最深的組合（美股 Y／Z／2022空頭：S6 −13.1%、W21 −12.1%、W36 −12.1%；全體平均 −7.6%，約 1.6～1.7 倍，跟台股標記的標準相當）。只提醒、不排除
HIGH_DD_COMBOS = [
    ("S6", ["高特有波動(年化≥60%)", "近1季財報EPS大幅優於預期(≥10%)", "漲時量≥跌時量1.5倍(近20日)"]),
    ("W21", ["多方力道≥80", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"]),
    ("W36", ["多方力道≥80", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"]),
]


def high_dd_hits(row):
    fs = row.get('_flagset') if isinstance(row, dict) else None
    if fs is None:
        return []
    return [nm for nm, c in HIGH_DD_COMBOS if all(x in fs for x in c)]


# 2026-11-09 四大前30組合：全部組合（S／#／M／W／F，筆數≥100）依美股 Y／Z＋2022空頭合併統計，各取報酬、飆股率、勝率最高與回撤最深的前30組；命中就在名稱欄註記（數字＝命中幾組）
TOP30_LABELS = [("ret", "💰", "報酬", "平均20日報酬最高"), ("moon", "🚀", "飆股", "飆股率（20日漲≥20%）最高"), ("win", "🏆", "勝率", "20日勝率最高"), ("dd", "⚠️", "回撤", "20日內平均最大回撤最深")]
TOP30_COMBOS = {
    "ret": [
        ("F283", ["大盤跌破60日均線", "近3日向上跳空缺口", "母子懷抱(低檔)剛形成"], 9.5),
        ("F39", ["大盤跌破60日均線", "布林通道收窄(寬度近半年最低20%)", "母子懷抱(低檔)剛形成"], 7.6),
        ("F1", ["爆量(≥2倍均量)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 6.9),
        ("W28", ["多方力道≥80", "近20日財報跳空上漲", "短線過熱(高於月線≥20%)"], 6.3),
        ("M33", ["KDJ近3日內死亡交叉", "大盤跌破60日均線", "夜星剛形成"], 6.2),
        ("F17", ["KDJ近3日內死亡交叉", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"], 6.0),
        ("F109", ["半年強勢(6-1月勝大盤≥10%)", "漲時量≥跌時量1.5倍(近20日)", "母子懷抱(高檔)剛形成"], 5.9),
        ("F226", ["KDJ近3日內死亡交叉", "創52週新高", "短線過熱(高於月線≥20%)"], 5.6),
        ("F13", ["中期強勢(12-1月勝大盤≥20%)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"], 5.6),
        ("F3", ["爆量(≥1.5倍均量)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 5.3),
        ("F11", ["多方力道≥80", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"], 5.2),
        ("#5", ["大盤跌破60日均線", "型態成形中", "夜星剛形成"], 5.1),
        ("#3", ["大盤跌破60日均線", "型態剛形成(剛突破)", "夜星剛形成"], 5.1),
        ("#6", ["大盤跌破60日均線", "型態突破確認", "夜星剛形成"], 5.1),
        ("#4", ["大盤跌破60日均線", "夜星剛形成"], 5.1),
        ("F9", ["中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], 5.0),
        ("F6", ["KDJ近3日內死亡交叉", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 4.9),
        ("F10", ["爆量(≥2倍均量)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], 4.9),
        ("#8", ["大盤跌破20日均線", "大盤跌破60日均線", "夜星剛形成"], 4.9),
        ("F116", ["KDJ近3日內死亡交叉", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"], 4.8),
        ("W32", ["近20日財報跳空上漲", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], 4.8),
        ("F28", ["多方力道≥80", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"], 4.8),
        ("F208", ["近1季財報EPS優於預期", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], 4.7),
        ("#9", ["KDJ近3日內黃金交叉", "大盤跌破60日均線", "母子懷抱(低檔)剛形成"], 4.7),
        ("W13", ["大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)", "近5日跌幅≥8%(短線超跌)"], 4.7),
        ("F20", ["爆量(≥1.5倍均量)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], 4.6),
        ("F148", ["半年強勢(6-1月勝大盤≥10%)", "均線多頭排列(5>20>60且站上月線)", "近5日跌幅≥8%(短線超跌)"], 4.6),
        ("F7", ["近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 4.6),
        ("F292", ["多方力道≥80", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"], 4.6),
        ("F18", ["中期強勢(12-1月勝大盤≥20%)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"], 4.6),
    ],
    "moon": [
        ("M33", ["KDJ近3日內死亡交叉", "大盤跌破60日均線", "夜星剛形成"], 24.4),
        ("F223", ["近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)", "夜星剛形成"], 21.5),
        ("F9", ["中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], 20.5),
        ("F13", ["中期強勢(12-1月勝大盤≥20%)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"], 20.5),
        ("F7", ["近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 20.4),
        ("F39", ["大盤跌破60日均線", "布林通道收窄(寬度近半年最低20%)", "母子懷抱(低檔)剛形成"], 20.4),
        ("F283", ["大盤跌破60日均線", "近3日向上跳空缺口", "母子懷抱(低檔)剛形成"], 20.3),
        ("#8", ["大盤跌破20日均線", "大盤跌破60日均線", "夜星剛形成"], 20.2),
        ("F24", ["大盤站上20日均線", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 20.1),
        ("#3", ["大盤跌破60日均線", "型態剛形成(剛突破)", "夜星剛形成"], 20.1),
        ("#6", ["大盤跌破60日均線", "型態突破確認", "夜星剛形成"], 20.1),
        ("#5", ["大盤跌破60日均線", "型態成形中", "夜星剛形成"], 20.1),
        ("#4", ["大盤跌破60日均線", "夜星剛形成"], 20.1),
        ("F3", ["爆量(≥1.5倍均量)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 20.1),
        ("F1", ["爆量(≥2倍均量)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 20.1),
        ("F6", ["KDJ近3日內死亡交叉", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 20.1),
        ("F17", ["KDJ近3日內死亡交叉", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"], 19.9),
        ("F226", ["KDJ近3日內死亡交叉", "創52週新高", "短線過熱(高於月線≥20%)"], 19.5),
        ("F41", ["近1季財報EPS優於預期", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 19.5),
        ("F252", ["半年強勢(6-1月勝大盤≥10%)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"], 19.4),
        ("F153", ["半年強勢(6-1月勝大盤≥10%)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], 19.4),
        ("F25", ["中期強勢(12-1月勝大盤≥20%)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"], 19.3),
        ("F67", ["強勢突破盤", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 19.2),
        ("F55", ["大盤站上60日均線", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 19.1),
        ("F18", ["中期強勢(12-1月勝大盤≥20%)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"], 19.1),
        ("F74", ["多方力道≥80", "漲時量≥跌時量1.5倍(近20日)", "近5日跌幅≥8%(短線超跌)"], 19.1),
        ("F47", ["爆量(≥1.5倍均量)", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], 19.1),
        ("F31", ["近20日強於大盤≥10%", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], 19.1),
        ("F135", ["大盤站上20日均線", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], 19.0),
        ("F93", ["近20日強於大盤≥10%", "中期強勢(12-1月勝大盤≥20%)", "夜星剛形成"], 19.0),
    ],
    "win": [
        ("F283", ["大盤跌破60日均線", "近3日向上跳空缺口", "母子懷抱(低檔)剛形成"], 68.2),
        ("#2", ["爆量(≥2倍均量)", "大盤站上20日均線", "大盤跌破60日均線"], 62.1),
        ("F39", ["大盤跌破60日均線", "布林通道收窄(寬度近半年最低20%)", "母子懷抱(低檔)剛形成"], 61.1),
        ("W13", ["大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)", "近5日跌幅≥8%(短線超跌)"], 59.7),
        ("F74", ["多方力道≥80", "漲時量≥跌時量1.5倍(近20日)", "近5日跌幅≥8%(短線超跌)"], 59.5),
        ("W24", ["量能斜率轉強(近5日均量>近10日均量20%以上)", "大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)"], 59.4),
        ("M33", ["KDJ近3日內死亡交叉", "大盤跌破60日均線", "夜星剛形成"], 59.1),
        ("W51", ["大盤跌破60日均線", "近1季財報EPS低於預期", "近5日跌幅≥8%(短線超跌)"], 59.0),
        ("W28", ["多方力道≥80", "近20日財報跳空上漲", "短線過熱(高於月線≥20%)"], 58.5),
        ("M28", ["多方力道≥65", "突破ABC修正下降切線剛形成", "突破飆股大量黑K最高點剛形成"], 58.2),
        ("W27", ["大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)", "連續放量(近3日均量≥1.5倍前20日均量)"], 58.2),
        ("W11", ["量能區間高檔(≥90百分位)", "大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)"], 58.1),
        ("W4", ["布林通道低檔(≤20%)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"], 58.1),
        ("W19", ["大盤跌破60日均線", "近1季財報EPS低於預期", "中期強勢(12-1月勝大盤≥20%)"], 58.0),
        ("W26", ["相對強弱為負(弱於大盤)", "量能區間高檔(≥90百分位)", "大盤跌破60日均線"], 58.0),
        ("W8", ["相對強弱為負(弱於大盤)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"], 58.0),
        ("F230", ["多方力道≥80", "近20日強於大盤≥10%", "近5日跌幅≥8%(短線超跌)"], 57.9),
        ("M20", ["多方力道≥80", "爆量(≥1.5倍均量)", "突破ABC修正下降切線剛形成"], 57.9),
        ("#9", ["KDJ近3日內黃金交叉", "大盤跌破60日均線", "母子懷抱(低檔)剛形成"], 57.9),
        ("#3", ["大盤跌破60日均線", "型態剛形成(剛突破)", "夜星剛形成"], 57.8),
        ("#4", ["大盤跌破60日均線", "夜星剛形成"], 57.8),
        ("#5", ["大盤跌破60日均線", "型態成形中", "夜星剛形成"], 57.8),
        ("#6", ["大盤跌破60日均線", "型態突破確認", "夜星剛形成"], 57.8),
        ("#21", ["布林通道低檔(≤20%)", "相對強弱為正(強於大盤)", "爆量(≥1.5倍均量)"], 57.7),
        ("W23", ["量能斜率轉強(近5日均量>近10日均量20%以上)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"], 57.7),
        ("F272", ["KDJ近3日內死亡交叉", "距52週高點≤5%", "短線過熱(高於月線≥20%)"], 57.5),
        ("W49", ["量能區間高檔(≥90百分位)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"], 57.4),
        ("W2", ["大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)"], 57.4),
        ("F226", ["KDJ近3日內死亡交叉", "創52週新高", "短線過熱(高於月線≥20%)"], 57.3),
        ("W15", ["量能區間高檔(≥90百分位)", "大盤跌破60日均線", "近1季財報EPS優於預期"], 57.3),
    ],
    "dd": [
        ("F190", ["KDJ近3日內黃金交叉", "近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"], -16.6),
        ("F118", ["回後買上漲全通過", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], -16.3),
        ("F15", ["KDJ近3日內黃金交叉", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], -15.9),
        ("F22", ["KDJ近3日內黃金交叉", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], -15.8),
        ("F255", ["MACD近3日內黃金交叉", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], -15.7),
        ("F93", ["近20日強於大盤≥10%", "中期強勢(12-1月勝大盤≥20%)", "夜星剛形成"], -15.6),
        ("F2", ["多方力道≥80", "量能區間高檔(≥90百分位)", "近5日跌幅≥8%(短線超跌)"], -15.6),
        ("F225", ["半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], -15.5),
        ("F290", ["近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"], -15.5),
        ("F273", ["相對強弱為正(強於大盤)", "近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"], -15.4),
        ("F166", ["KDJ近3日內黃金交叉", "回後買上漲全通過", "短線過熱(高於月線≥20%)"], -15.4),
        ("F256", ["布林通道高檔(≥80%)", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], -15.4),
        ("F227", ["相對強弱為正(強於大盤)", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], -15.4),
        ("F236", ["多方力道≥65", "MACD近3日內黃金交叉", "短線過熱(高於月線≥20%)"], -15.4),
        ("F191", ["近20日強於大盤≥10%", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], -15.4),
        ("F186", ["近20日強於大盤≥10%", "半年強勢(6-1月勝大盤≥10%)", "近5日跌幅≥8%(短線超跌)"], -15.3),
        ("F262", ["近1季財報EPS低於預期", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], -15.3),
        ("F102", ["爆量(≥2倍均量)", "近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"], -15.2),
        ("F26", ["中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], -15.2),
        ("F135", ["大盤站上20日均線", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], -15.1),
        ("F187", ["近1季財報EPS低於預期", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"], -15.1),
        ("F27", ["相對強弱為正(強於大盤)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], -15.1),
        ("F52", ["布林通道高檔(≥80%)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], -15.1),
        ("F55", ["大盤站上60日均線", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], -15.1),
        ("F31", ["近20日強於大盤≥10%", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"], -15.0),
        ("F297", ["半年強勢(6-1月勝大盤≥10%)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"], -15.0),
        ("F193", ["半年強勢(6-1月勝大盤≥10%)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"], -15.0),
        ("F72", ["KDJ近3日內死亡交叉", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"], -14.9),
        ("F153", ["半年強勢(6-1月勝大盤≥10%)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"], -14.9),
        ("F196", ["布林通道高檔(≥80%)", "回後買上漲全通過", "短線過熱(高於月線≥20%)"], -14.9),
    ],
}


def top30_hits(row):
    """回傳 {'ret': [組合代號...], ...}，只列有命中的類別"""
    out = {}
    for k, _, _, _ in TOP30_LABELS:
        L = TOP30_COMBOS.get(k) or []
        idx = matched_combos(row, [c for _, c, _ in L])
        if idx:
            out[k] = [L[i][0] for i in idx]
    return out


def top30_tags(row):
    h = top30_hits(row)
    return ''.join(f" {e}{n}{len(h[k]) if len(h[k]) > 1 else ''}" for k, e, n, _ in TOP30_LABELS if k in h)


STAR_N = 5   # 2026-11-09 ⭐精選5


def mark_star(main, k=STAR_N):
    """2026-11-09 ⭐精選5：主力前20檔裡「命中 S／W 組合數最多」的5檔，同數選60日波動低；大盤跌破60日線不標（空頭集中5檔虧更多）。
    回測（美股 V／Y／Z、台股上櫃三年；勝率等用另一組樣本算）：多頭年化 +13～+58 個百分點、回撤深 6～16 點；空頭 台股上櫃 2022 −16%（20檔 +4%）"""
    main = main.copy()
    main['精選'] = ''
    if not len(main) or 'S+W命中數' not in main.columns:
        return main, None
    top = main.head(PICK_N)
    b60 = pd.to_numeric(top['_b60'], errors='coerce') if '_b60' in top.columns else pd.Series(dtype=float)
    up = None if not b60.notna().any() else bool(b60.mean() >= 0.5)
    if up is False:
        return main, up
    v = pd.to_numeric(top['_vol'], errors='coerce').fillna(1e9) if '_vol' in top.columns else 0
    sel = top.assign(_v=v).sort_values(['S+W命中數', '_v'], ascending=[False, True]).head(k).index
    main.loc[sel, '精選'] = '⭐'
    return main, up


FACTOR_N = 20
FACTOR_F_MIN = 6   # 2026-11-22 只從 F 分數≥6 的股票選；大盤「急跌」或「V型反彈」時暫停（見 market_regime）
FACTOR_SEC_CAP = 5   # 2026-11-22 同類股（FMP sector）最多5檔：十年回測 28.2→28.5%、43.4→44.6%、23.2→24.4%，回撤持平或略淺；2026/10～11 軟體股崩跌時回撤少約2pp   # 2026-11-20 美股每月因子選股：檔數


# 2026-11-20 追高擁擠組合（S2／W42／S7）：因子前20 排除這三組後，兩段回撤 −19.4→−17.5%、−35.1→−30.2%，報酬不變（29.9→28.9%、22.0→22.8%）
FACTOR_CHASE_COMBOS = [
    ['近20日強於大盤≥10%', '中期強勢(12-1月勝大盤≥20%)', 'CMF資金流買方佔優(近20日≥0.1)'],
    ['多方力道≥65', '中期強勢(12-1月勝大盤≥20%)', 'CMF資金流買方佔優(近20日≥0.1)'],
    ['高Beta(>1.5)', '布林通道高檔(≥80%)', 'CMF資金流買方佔優(近20日≥0.1)'],
]


def rocket_flag(row, b):
    """2026-11-21 🚀修正期強勢股（只提醒）＝W13＋W16＋W14 的即時版：大盤跌破60日線、中期強勢(12-1月勝大盤≥20)、半年強勢(6-1月勝大盤≥10)、
    近20日仍強於大盤、而且近10天內曾出現「5日跌≥8%」。十年回測（起漲前10天同時命中這3組）：之後60日超額 +8.7／+8.2／+10.0pp，
    半年內漲一倍的機率是一般股票 6～15 倍；但訊號集中在少數幾次大盤修正，放進20檔優先買反而變差，所以只標記"""
    try:
        if row.get('benchmarkAbove60') not in (0, False, 0.0):
            return False
        if not (isnum(row.get('rs12_1')) and row['rs12_1'] >= 20 and isnum(row.get('rs6_1')) and row['rs6_1'] >= 10
                and isnum(row.get('relStrength20')) and row['relStrength20'] > 0):
            return False
        c = b.close if b is not None else []
        if len(c) < 16:
            return False
        return any(c[i - 5] > 0 and c[i] / c[i - 5] - 1 <= -0.08 for i in range(len(c) - 10, len(c)))
    except Exception:  # noqa
        return False


MKT_PAUSE_DAYS = 120   # 2026-11-23 急跌後暫停 F≥6 門檻的天數


def spy_regime(closes, dates):
    """2026-11-22 大盤狀態（用 SPY 收盤）：
    急跌＝收盤比60日高點低≥15% 而且 比30日高點低≥10%（跌得又深又快）；
    急跌後＝最近一次急跌在120天內（2026-11-23 改：原本「90天內且反彈≥10%」在 2020 下半年太早恢復 F 門檻，14組樣本 改成120天 回撤勝 11→12/14）；其餘＝正常。
    12組半年樣本：F≥6 只在「正常」時套用 → 平均報酬 +6.6→+8.5%、回撤 −19.4→−17.3%（報酬勝 7/12、回撤勝 9/12）；
    一律套用 F≥6 只有 +5.8%（2020 COVID 反彈大輸）。2022 上半年那種慢慢跌的空頭仍會套用（F≥6 那段 +9.6% vs −2.0%）。
    回傳 (狀態, 說明)"""
    c = [x for x in closes if x]
    if len(c) < 61:
        return '正常', '大盤資料不足，視為正常'
    n = len(c)
    crash = [False] * n
    for i in range(60, n):
        h60, h30 = max(c[i - 59:i + 1]), max(c[i - 29:i + 1])
        crash[i] = c[i] / h60 - 1 <= -0.15 and c[i] / h30 - 1 <= -0.10
    dd60 = (c[-1] / max(c[-60:]) - 1) * 100
    up = (c[-1] / min(c[-60:]) - 1) * 100
    info = f'SPY 距60日高點 {dd60:+.1f}%、距60日低點 {up:+.1f}%'
    if crash[-1]:
        return '急跌', info
    last = max((i for i in range(n) if crash[i]), default=None)
    if last is not None:
        try:
            days = (dt.date.fromisoformat(str(dates[-1])[:10]) - dt.date.fromisoformat(str(dates[last])[:10])).days
        except Exception:  # noqa
            days = (n - 1 - last) * 1.45
        if days <= MKT_PAUSE_DAYS:
            return 'V反彈', info + f'（{str(dates[last])[:10]} 急跌，{int(days)} 天前；120 天後恢復 F 門檻）'
    return '正常', info


def fscore_tag(f, fp):
    """2026-11-22 F 分數標記（只提醒、不排除）。12組半年樣本：只買 F≥6 平均回撤 −19.4→−17.3%（9/12 組較淺），
    但報酬 +6.6→+5.8%（2018 年底急跌、2020 COVID 反彈都大幅落後）。F 從≥6 掉到<6（財報轉差）之後60日平均落後大盤 1.6pp"""
    if f is None or (isinstance(f, float) and np.isnan(f)):
        return ''
    f = int(f)
    if f >= 6:
        return str(f)
    dropped = fp is not None and not (isinstance(fp, float) and np.isnan(fp)) and fp >= 6
    return f'{f} ⚠️' + ('↓轉差' if dropped else '')


def factor_overheat(df):
    """2026-11-21 ⚠️飆股過熱（只提醒、不排除）：近60日已漲≥50%，CMF 或 +DI 在這次分析前20%，而且近3日沒有爆量（量能比不在前20%）。
    十年回測：已漲≥50% 的股票之後60日，CMF／+DI 前20% 比後20% 少 1～12pp、大盤站上20日線再少 3～12pp；近3日爆量反而多 3～19pp。
    因子20檔排除這類股票：年化 28.2→28.1%、43.4→45.6%、23.2→23.8%（改善在誤差內，所以只標記）"""
    if df is None or not len(df):
        return pd.Series(dtype=bool)
    q = lambda c: pd.to_numeric(df[c], errors='coerce').rank(pct=True) if c in df.columns else pd.Series(np.nan, index=df.index)
    p60 = pd.to_numeric(df['_p60'], errors='coerce') if '_p60' in df.columns else pd.Series(np.nan, index=df.index)
    return ((p60 >= 50) & ((q('_cmf') >= 0.8) | (q('_pdi') >= 0.8)) & ~(q('_v3') >= 0.8)).fillna(False)


def factor_holding_check(df, ids):
    """2026-11-20 🔎 持股體檢：把手上股票放進這次全美股因子排名裡看位置。
    十年回測（大盤從60日高點跌超過10～15% 時、個股已從一年高點跌≥50%）：因子排名前30% 之後120日平均 +59～+78%（上漲 77～84%），
    中間 40% 只有 +8～+11%、後30% +26～+30%；同期大盤 +17～+26%。所以前30% 續抱，其餘考慮換成本月因子選股20檔"""
    if df is None or not len(df) or '_rs6' not in df.columns:
        return None
    d = df.copy()
    r6 = pd.to_numeric(d['_rs6'], errors='coerce')
    ac = pd.to_numeric(d['_accr'], errors='coerce').clip(-100, 100) if '_accr' in d.columns else pd.Series(np.nan, index=d.index)
    d = d[r6.notna()]
    sc = (r6.loc[d.index].rank(pct=True) + (-ac.loc[d.index]).rank(pct=True).fillna(0.5)) / 2
    pct = sc.rank(pct=True)
    oh = factor_overheat(df)
    want = [x.strip().upper() for x in ids if x.strip()]
    rows = []
    for t in want:
        m = d[d['股票'].astype(str).str.upper() == t]
        if not len(m):
            rows.append({'股票': t, '名稱': '', '因子分數': None, '排名': '不在這次分析中', '半年動能(勝大盤pp)': None, '應計比率%': None,
                         '距一年高點%': None, '追高組合': '', '🚀修正期強勢': '', 'F分數': '', '⚠️飆股過熱': '', '建議': '加進股票池／自選清單一起跑全美股分析'})
            continue
        i = m.index[0]; r = d.loc[i]; top = (1 - pct.loc[i]) * 100
        ch = bool(r.get('_chase')) if '_chase' in d.columns else False
        adv = ('🟢 續抱（前30%，急跌後反彈最強）' if top <= 30 and not ch else
               '🟡 前30%但屬追高擁擠組合，續抱但不加碼' if top <= 30 else
               '🔴 考慮換成本月因子選股（中間段急跌後反彈最弱）' if top <= 70 else
               '🟠 弱勢，考慮換成本月因子選股')
        h52 = pd.to_numeric(r.get('_hi52'), errors='coerce')
        rows.append({'股票': t, '名稱': r.get('名稱', ''), '因子分數': round(float(sc.loc[i]) * 100, 1), '排名': f'前 {top:.0f}%（{int((pct > pct.loc[i]).sum()) + 1}／{len(d)}）',
                     '半年動能(勝大盤pp)': round(float(r6.loc[i]), 1), '應計比率%': None if pd.isna(ac.loc[i]) else round(float(ac.loc[i]), 1),
                     '距一年高點%': None if pd.isna(h52) else round(float(h52), 1), '追高組合': '是' if ch else '',
                     '🚀修正期強勢': '🚀' if bool(r.get('_rocket')) else '', 'F分數': fscore_tag(r.get('_fs'), r.get('_fsp')),
                     '⚠️飆股過熱': '⚠️' if bool(oh.get(i, False)) else '', '建議': adv + ('；⚠️飆股過熱：下次換股可優先換掉' if bool(oh.get(i, False)) else '')
                     + ('；🚀修正期強勢股：歷史上反彈最強，短線急跌不要急著賣' if bool(r.get('_rocket')) else '')
                     + ('；F 分數從≥6 掉到<6（財報轉差）：下次換股可優先換掉' if '轉差' in fscore_tag(r.get('_fs'), r.get('_fsp')) else '')})
    return pd.DataFrame(rows)


# 2026-12-05 📏 股價預估區間：不猜單一價位，給「20 個交易日後的 10%／50%／90% 位置」。
# 波動 σ（年化）＝ √[(Beta60 × VIX)² ＋ 特有波動60²]；有跑🧭選擇權風險體檢就改用該檔的價平隱含波動。
# 區間倍數用回測校準（不是常態分布假設）：2024/11～2026/10 美股 67.5 萬筆，報酬 ln(1+ret20d)／(σ√(20/252)) 的分位數。
# 驗證：前一半資料校準、後一半測，實際落在 10%～90% 區間 78.6%（目標 80%）；用選擇權 IV 當 σ（S&P 500 1.9 萬筆）81.8%。
# 因子十分組只讓中心偏移 ≤0.5%／20日（第10組 20日均報酬比全體多 +0.4pp），遠小於波動，所以中心≈現價。
# 大盤崩跌時會失準：2008/09～2009/03 實際跌破下緣 25.5%（應 10%）；2009 反彈期跌破只有 1%。
PRANGE_ZQ = ((0.05, -1.664), (0.10, -1.234), (0.25, -0.611), (0.50, 0.012), (0.75, 0.613), (0.90, 1.168), (0.95, 1.533))
PRANGE_DEC_EX = (-0.16, -0.15, -0.12, -0.24, -0.01, 0.04, -0.08, 0.03, 0.28, 0.40)   # 因子十分組 20日均報酬－全體（pp）
PRANGE_DAYS = 20


def prange_sigma(ivol, beta, vix, iv=None):
    """年化波動（小數）：優先用選擇權價平 IV（%），否則 Beta×VIX 與特有波動合成"""
    if isnum(iv) and iv > 0:
        return min(max(iv / 100, 0.08), 3.0)
    if not isnum(ivol):
        return None
    b = min(max(beta, -1), 4) if isnum(beta) else 1.0
    v = vix if isnum(vix) and vix > 0 else 18.0
    return min(max(math.sqrt((b * v / 100) ** 2 + (min(max(ivol, 5), 300) / 100) ** 2), 0.10), 3.0)


def prange_cdf(z):
    """校準過的 z 累積機率（表內線性內插，表外用常態尾巴接）"""
    q = PRANGE_ZQ
    if z <= q[0][1]:
        return q[0][0] * _ncdf(z) / _ncdf(q[0][1])
    if z >= q[-1][1]:
        return 1 - (1 - q[-1][0]) * (1 - _ncdf(z)) / (1 - _ncdf(q[-1][1]))
    for (p0, z0), (p1, z1) in zip(q, q[1:]):
        if z0 <= z <= z1:
            return p0 + (p1 - p0) * (z - z0) / (z1 - z0)
    return 0.5


def prange_one(S, sig, days=PRANGE_DAYS):
    """→ dict(p10, p50, p90, pDn10, pUp10)；S 現價、sig 年化波動（小數）"""
    if not (isnum(S) and S > 0 and isnum(sig) and sig > 0):
        return None
    st_ = sig * math.sqrt(days / 252)
    zq = dict(PRANGE_ZQ)
    return dict(p10=S * math.exp(zq[0.10] * st_), p50=S * math.exp(zq[0.50] * st_), p90=S * math.exp(zq[0.90] * st_),
                pDn10=prange_cdf(math.log(0.9) / st_), pUp10=1 - prange_cdf(math.log(1.1) / st_))


def prange_table(df, ids, ivmap=None):
    """df＝分析結果（含 股票／股價／_vol／_beta／_vix／_rs6／_accr）；ids＝要估的股票；ivmap＝{股票: 選擇權價平IV%}"""
    if df is None or not len(df):
        return None
    ivmap = ivmap or {}
    d = df.copy()
    r6 = pd.to_numeric(d.get('_rs6'), errors='coerce') if '_rs6' in d.columns else pd.Series(np.nan, index=d.index)
    ac = pd.to_numeric(d.get('_accr'), errors='coerce') if '_accr' in d.columns else pd.Series(np.nan, index=d.index)
    f = (r6.rank(pct=True) + (-ac).rank(pct=True).fillna(0.5)) / 2
    dec = np.ceil(f.rank(pct=True) * 10).clip(1, 10)
    key = d['股票'].astype(str).str.upper()
    rows = []
    for t in ids:
        t = str(t).strip().upper()
        m = d[key == t]
        if not len(m):
            rows.append({'股票': t, '說明': '— 不在這次分析的股票裡'})
            continue
        i = m.index[0]
        r = m.iloc[0]
        S = pd.to_numeric(r.get('股價'), errors='coerce')
        iv = ivmap.get(t)
        sig = prange_sigma(r.get('_vol'), r.get('_beta'), r.get('_vix'), iv)
        o = prange_one(S, sig)
        if o is None:
            rows.append({'股票': t, '名稱': r.get('名稱', ''), '說明': '— 缺股價或波動資料'})
            continue
        dc = int(dec.loc[i]) if pd.notna(dec.loc[i]) else None
        rows.append({'股票': t, '名稱': r.get('名稱', ''), '現價': round(float(S), 2),
                     '年化波動%': round(sig * 100, 0), '波動來源': '選擇權IV' if isnum(iv) and iv > 0 else '歷史',
                     '20日後 10%位置': round(o['p10'], 2), '中位數': round(o['p50'], 2), '90%位置': round(o['p90'], 2),
                     '區間幅度%': f"−{(1 - o['p10'] / S) * 100:.0f}／+{(o['p90'] / S - 1) * 100:.0f}",
                     '跌≥10%機率': f"{o['pDn10'] * 100:.0f}%", '漲≥10%機率': f"{o['pUp10'] * 100:.0f}%",
                     '因子十分組': (f'第{dc}組' if dc else '—'),
                     '該組歷史20日超額pp': (f'{PRANGE_DEC_EX[dc - 1]:+.2f}' if dc else '—')})
    return pd.DataFrame(rows)


# 2026-12-06 📊 本月配置建議（組合B＋保險）
# 回測（2024/11～2026/10 全部股票，10 個起點平均；2026-12-07 修正舊資料缺欄位造成的股票池缺漏後重算）：因子前10 年化 +29.2%（+9～+60）／平均回撤 −32.5%；組合B +25.7%（+18～+40）／−24.4%
# 驗證：2008/09～09/03 崩盤 因子10 −58%、組合B −55%、組合B＋保險 −30%（回撤 −18%）；2009 反彈 +59／+82／+53%；2011 +16／+29／+24%
# 保險＝SPY 在 200 日線下「而且」200 日線 20 天內往下彎 → 全部減半改放 SHY（只看跌破會在 V 型反彈吃虧：2025/4、2009）
# 2026-12-09 拿掉 10% 飆股：2017～2026 共 19 段，飆股 5 檔（排除核心後飆股率最高）單獨串接年化 −0.8%（+30% 停利 +3.6%）、10 年最大回撤約 −79%
#   （因子前10 +18.7%／−37.5%；全部等權 +10.4%／−34.5%）→ 固定組合B改 60% 因子＋40% QQQ；不用 ETF 改 60% 因子＋40% 穩健
ALLOC_CORE, ALLOC_ETF, ALLOC_MOON = 0.60, 0.40, 0.0
ALLOC_ETF_SYM, ALLOC_SAFE_SYM = 'QQQ', 'SHY'
ALLOC_CORE_N, ALLOC_MOON_N, ALLOC_MOON_TP = 10, 5, 30


def alloc_insurance(tv):
    """→ (是否啟動, 說明)"""
    if not tv or not isnum(tv.get('d200')) or not isnum(tv.get('slope200')):
        return False, '🛡️ 保險：SPY 資料不足，不啟動'
    on = tv['d200'] < 0 and tv['slope200'] < 0
    txt = (f"SPY 距 200 日線 {tv['d200']:+.1f}%、200 日線 20 天斜率 {tv['slope200']:+.2f}%")
    return on, (f'🛡️ 保險：**啟動**（{txt}）→ 全部部位減半，另一半放 {ALLOC_SAFE_SYM}；站回 200 日線就恢復' if on
                else f'🛡️ 保險：未啟動（{txt}；要「跌破 200 日線」且「200 日線往下彎」才啟動）')


# 2026-12-07 不用 ETF：40% 改放「穩健動能10」＝特有波動最低 30% 的股票裡，依因子分數取前 10，同類股≤3、排追高組合、F≥6
# 回測（2026-12-07 重算）：2024/11～2026/10 C1（50因子10＋40穩健10＋10飆股）年化 +17.8%／平均回撤 −24.6%（因子10 +29.2%／−32.5%；QQQ 版 +25.7%／−24.4%）
#       2009 反彈 +64%（因子10 +59%）、2011 +23%（+16%）；2008 崩盤加保險（減半放現金）回撤 −18%（不加 −36%）
STABLE_N, STABLE_Q, STABLE_CAP = 10, 0.30, 3


def stable_picks(dff, exclude=(), n=STABLE_N):
    if dff is None or not len(dff) or '_vol' not in dff.columns:
        return pd.DataFrame()
    d = dff.copy()
    r6 = pd.to_numeric(d['_rs6'], errors='coerce')
    ac = pd.to_numeric(d.get('_accr'), errors='coerce') if '_accr' in d.columns else pd.Series(np.nan, index=d.index)
    d['_f'] = (r6.rank(pct=True) + (-ac).rank(pct=True).fillna(0.5)) / 2
    vol = pd.to_numeric(d['_vol'], errors='coerce')
    d = d[r6.notna() & vol.notna() & (vol <= vol.quantile(STABLE_Q))]
    if '_chase' in d.columns:
        d = d[~d['_chase'].fillna(False).astype(bool)]
    if '_fs' in d.columns and pd.to_numeric(d['_fs'], errors='coerce').notna().mean() > 0.3:
        d = d[pd.to_numeric(d['_fs'], errors='coerce') >= 6]
    d = d[~d['股票'].isin(list(exclude))].sort_values('_f', ascending=False)
    out, cnt = [], {}
    for i, sec in zip(d.index, d.get('_sec', pd.Series('', index=d.index)).fillna('')):
        if sec and cnt.get(sec, 0) >= STABLE_CAP:
            continue
        cnt[sec] = cnt.get(sec, 0) + 1
        out.append(i)
        if len(out) >= n:
            break
    return d.loc[out]


# 2026-12-08 🧭 依局勢自動配置（建議）
#   🔴 空頭（SPY 在 200 日線下且 200 日線 20 天內往下彎）→ 50% 因子前10（全市場）＋50% 現金
#   💻 科技領漲（QQQ 近 60 日報酬勝 SPY）→ 60% 因子前10（全市場・排除⚠️高風險）＋40% QQQ
#   🟡 科技轉弱（其他）→ 100% 因子前10（全市場）
#   回測（全期約年化／平均回撤／最差回撤）：舊資料 19 段 2017～2026：+25.6%／−8.6%／−24.9%（因子前10 +23.8%／−12.3%／−31.1%；組合B +21.4%／−9.5%／−25.8%）
#            新資料 3 段 2021/12～2023/06（含 2022 空頭、有 F 分數）：+14.9%／−8.0%／−10.7%（組合B +3.7%／−11.8%／−17.2%）
#   比較過：轉弱時仍放 20% QQQ＋10% 飆股 → 19 段 +23.3%、新 3 段 +7.3%；所以轉弱時全放因子股、不放飆股
#   ⚠️ 三個狀態的切法是看過這些資料後選的，仍屬樣本內，之後新段落要繼續驗證
def alloc_state(insured, rel60):
    if insured:
        return '空頭'
    if isnum(rel60) and rel60 > 0:
        return '科技領漲'
    return '科技轉弱'


# 2026-12-08 ⚠️平靜過熱＝SPY 高於 200 日線 ≥5% 且 VIX <16：2017～2026 這種時候因子前10 之後 20 日平均只 +0.33%（平時 +2.25%），
#   排除⚠️高風險 +0.71%；放進 🧭（科技轉弱時改用排除版）19 段年化 +25.6→+26.2%，小幅改善。2026 下半年動能失靈期就是這種狀態
#   ⚠️ 新版回測第 1 段（2026/06～11）改用排除版 +18.4→+19.6%，第 2 段（2025/12～2026/06）+28.1→+17.1% → 不自動改核心，只顯示提醒
ALLOC_CALM_D200, ALLOC_CALM_VIX = 5.0, 16.0


def alloc_calm(tv, vix):
    return bool(tv and isnum(tv.get('d200')) and tv['d200'] >= ALLOC_CALM_D200 and isnum(vix) and vix < ALLOC_CALM_VIX)


# 2026-12-09 🧭 核心選股來源（資金少時省手續費）
#   回測（舊資料 19 段串成十年、10 個起點平均；年化／平均回撤／最差回撤）：
#     全市場前10 +24.3%／−25.6%／−31.4%；S&P＋NDX 前5 +33.7%／−22.9%／−28.9%；核心各半 +29.2%／−22.8%／−30.1%
#   新版 9 段（2021/12～2026/10）平均年化：全市場前10 +18.8%（最差段 +0.8%）；S&P＋NDX 前5 +28.7%（最差段 −9.8%，2024/12 段、2026/06 段落後約 10 點）
#   交易筆數：全市場前10 約 150 筆／年、前5 約 70 筆／年；「跌出前 8／10／15 才換」只少 11～23 筆但年化少 3～5 點 → 不採用
#   ⚠️ S&P＋NDX 用的是「現在」的成分股回測，有存活者偏差，只選 5 檔時影響更大
ALLOC_CORE_OPTS = ('全市場前10（預設）', 'S&P＋NDX 前5（資金少／省手續費）', '核心各半（S&P＋NDX 前5＋全市場前10）')


def alloc_auto(fp_cur, fp_n1, insured, rel60, capital=None, calm=False, fp_sp=None, core_mode=ALLOC_CORE_OPTS[0]):
    stt = alloc_state(insured, rel60)
    rows = []
    sp_ok = fp_sp is not None and len(fp_sp) > 0
    mode = core_mode if sp_ok else ALLOC_CORE_OPTS[0]

    def core1(fp, w, tag, n):
        c = fp.head(n)
        for _, r in c.iterrows():
            rows.append(dict(部位=f'核心：因子選股（{tag}）', 股票=r['股票'], 名稱=r.get('名稱', ''), 股價=r.get('股價'),
                             權重=w / max(len(c), 1), 操作='每月換股'))

    def core(fp_all, w, tag):
        excl = '排除' in tag
        spx = fp_sp
        if excl and sp_ok and '⚠️高風險' in fp_sp.columns:
            spx = fp_sp[fp_sp['⚠️高風險'] != '⚠️']
        stag = 'S&P＋NDX' + ('・排除⚠️高風險' if excl else '')
        if mode == ALLOC_CORE_OPTS[1]:
            core1(spx, w, stag + ' 前5', 5)
        elif mode == ALLOC_CORE_OPTS[2]:
            core1(spx, w / 2, stag + ' 前5', 5)
            core1(fp_all, w / 2, tag + ' 前10', ALLOC_CORE_N)
        else:
            core1(fp_all, w, tag, ALLOC_CORE_N)
    if stt == '空頭':
        core(fp_cur, 0.5, '全市場')
        rows.append(dict(部位='保險', 股票='現金', 名稱='（或短期美債）', 股價=None, 權重=0.5, 操作='SPY 站回 200 日線或 200 日線轉上再買回'))
    elif stt == '科技領漲':
        core(fp_n1, 0.6, '全市場・排除⚠️高風險')
        rows.append(dict(部位='大盤 ETF', 股票=ALLOC_ETF_SYM, 名稱='Nasdaq-100 ETF', 股價=None, 權重=0.4, 操作='QQQ 轉弱（近60日輸SPY）就賣、改買因子股'))
    else:   # 2026-12-08b 平靜過熱不再自動改核心（新版第1段 +1.2pp、第2段 −11.0pp，合計負）
        core(fp_cur, 1.0, '全市場')
    if len(rows):   # 同一檔同時出現在兩個核心 → 合併權重
        _d = pd.DataFrame(rows)
        _d = _d.groupby('股票', sort=False).agg(部位=('部位', lambda x: '／'.join(dict.fromkeys(x))), 名稱=('名稱', 'first'),
                                                 股價=('股價', 'first'), 權重=('權重', 'sum'), 操作=('操作', 'first')).reset_index()
        rows = _d[['部位', '股票', '名稱', '股價', '權重', '操作']].to_dict('records')
    out = pd.DataFrame(rows)
    out['權重%'] = (out['權重'] * 100).round(1)
    if capital and capital > 0:
        out['金額$'] = (out['權重'] * capital).round(0)
        px = pd.to_numeric(out['股價'], errors='coerce')
        out['股數'] = np.where(px > 0, np.floor(out['金額$'] / px), np.nan)
    return stt, out.drop(columns=['權重'])


def alloc_plan(fp, dff, insured, capital=None, no_etf=False):
    """fp＝因子選股表；dff＝全部股票（含 最高飆股率%、股價）→ DataFrame；no_etf＝40% 改放穩健動能10、保險放現金"""
    k = 0.5 if insured else 1.0
    rows = []
    core = fp.head(ALLOC_CORE_N)
    for _, r in core.iterrows():
        rows.append(dict(部位='核心：因子選股', 股票=r['股票'], 名稱=r.get('名稱', ''), 股價=r.get('股價'),
                         權重=ALLOC_CORE * k / max(len(core), 1), 操作='每月換股（照因子選股表）'))
    stb = stable_picks(dff, exclude=list(core['股票'])) if no_etf else pd.DataFrame()
    if no_etf and len(stb):
        for _, r in stb.iterrows():
            rows.append(dict(部位='穩健：低波動動能', 股票=r['股票'], 名稱=r.get('名稱', ''), 股價=r.get('股價'),
                             權重=ALLOC_ETF * k / len(stb), 操作=f"每月換（個股特有波動約 {pd.to_numeric(r.get('_vol'), errors='coerce'):.0f}%）"))
    else:
        rows.append(dict(部位='大盤 ETF', 股票=ALLOC_ETF_SYM, 名稱='Nasdaq-100 ETF' + ('（找不到穩健股，暫用ETF）' if no_etf else ''),
                         股價=None, 權重=ALLOC_ETF * k, 操作='持有不動'))
    mo = pd.DataFrame()
    if ALLOC_MOON > 0 and dff is not None and '最高飆股率%' in dff.columns:
        mo = dff[pd.to_numeric(dff['最高飆股率%'], errors='coerce').notna() & ~dff['股票'].isin(core['股票'])].copy()
        if '飆股率筆數' in mo.columns:   # 2026-12-09 排除樣本不足的高飆股率
            _nn = pd.to_numeric(mo['飆股率筆數'], errors='coerce')
            mo = mo[_nn.isna() | (_nn >= LIVE_MIN_N)]
        mo['_m'] = pd.to_numeric(mo['最高飆股率%'], errors='coerce')
        mo['_n'] = pd.to_numeric(mo.get('_moonN', 0), errors='coerce').fillna(0) if '_moonN' in mo.columns else 0
        mo = mo.sort_values(['_m', '_n'], ascending=False).head(ALLOC_MOON_N)
    if len(mo):
        for _, r in mo.iterrows():
            px = pd.to_numeric(r.get('股價'), errors='coerce')
            rows.append(dict(部位=f"衛星：飆股（{r['_m']:.1f}%）", 股票=r['股票'], 名稱=r.get('名稱', ''), 股價=px,
                             權重=ALLOC_MOON * k / len(mo),
                             操作=(f'漲到 {px * (1 + ALLOC_MOON_TP / 100):.2f}（+{ALLOC_MOON_TP}%）就賣；不設停損；每月換' if pd.notna(px) else f'+{ALLOC_MOON_TP}% 就賣')))
    elif ALLOC_MOON > 0:
        rows.append(dict(部位='衛星：飆股', 股票='（本次沒有飆股命中）', 名稱='', 股價=None, 權重=0.0,
                         操作=f"這 {ALLOC_MOON:.0%} 先放{'核心因子股' if no_etf else ' ' + ALLOC_ETF_SYM}"))
    if insured:
        if no_etf:
            rows.append(dict(部位='保險', 股票='現金', 名稱='（或美國短期公債）', 股價=None, 權重=0.5, 操作='保險解除就買回股票'))
        else:
            rows.append(dict(部位='保險', 股票=ALLOC_SAFE_SYM, 名稱='1-3年美債 ETF', 股價=None, 權重=0.5, 操作='保險解除就賣回'))
    out = pd.DataFrame(rows)
    if not len(mo):   # 沒飆股：衛星部位併入 ETF（不用 ETF 時平均加到核心）
        if no_etf or ALLOC_ETF_SYM not in set(out['股票']):
            m_ = out['部位'] == '核心：因子選股'
            if m_.any():
                out.loc[m_, '權重'] += ALLOC_MOON * k / m_.sum()
        else:
            out.loc[out['股票'] == ALLOC_ETF_SYM, '權重'] += ALLOC_MOON * k
    out['權重%'] = (out['權重'] * 100).round(1)
    if capital and capital > 0:
        out['金額$'] = (out['權重'] * capital).round(0)
        px = pd.to_numeric(out['股價'], errors='coerce')
        out['股數'] = np.where(px > 0, np.floor(out['金額$'] / px), np.nan)
    return out.drop(columns=['權重'])


# 2026-12-08 因子選股排除三種「容易跌」的股票（排除後由下一名遞補）：
#   ① 距 52 週高點 ≤5%（已漲到頂、追高）② 低 Beta <0.8（動能股裡走勢平淡、沒有後勁）③ 近 20 日最大單日漲幅 <3%（平淡）
#   前20檔內的 20日超額差：① −1.78pp（6 段 5 段為負）② −1.64pp（6／6）③ −2.39pp（5／6）
#   10 檔組合年化（現行 → 排除後）：2024-26 +29.2→+38.3%；2023上 +13.9→+23.0%；2008 −58.1→−53.4%；2009 +58.6→+86.7%；2011 +15.5→+16.7%
#   回撤幾乎不變；下跌檔數比例也幾乎不變（約 45～50%，動能股的本質是少數大漲拉高平均），改善的是平均報酬
#   ⚠️ 條件是從同樣 6 段資料挑出來的（樣本內）。2026-12-08 用 2017～2026 共 19 段舊資料做樣本外驗證：只有 10／19 段較好——
#      2023 以後 7 段全部較好，但 2017～2022 的 12 段有 9 段較差（2018 下半 +36→+2%、2019/12～2020/6 +83→−10%）→ 只是近幾年的風格，改成預設不勾
#   另測「持有 5 天跌 ≥8%／≥5% 就出場」：19 段只贏 7／6 段，平均報酬不變或變差，回撤只少 1～2pp → 不採用
#   另用 2017～2021 找「因子股中容易跌的條件組合」再拿 2022～2026 驗證：找出 113 組，樣本外只有 42% 仍為負（等於隨機）
FACTOR_WEAK_EXCL = False


# 2026-12-08 ⚠️高風險因子股：回撤大「而且」平均報酬差的 5 種組合（2017～2026 共 19 段、因子前10 1.97 萬筆）
#   樂透股(近20日單日漲≥10%)＋高Beta>1.5：20日內平均最大跌幅 −16.2%、平均報酬 −0.2%（因子股整體 −9.8%／+2.6%）
#   高Beta＋中期弱勢(12-1月輸大盤≥20%) −15.1%／−0.7%；近20日強於大盤≥10%＋自由現金流為負 −14.9%／+0.8%
#   自由現金流為負＋近3日向上跳空 −14.4%／+0.8%；高特有波動≥60%＋高Beta −14.9%／+1.2%
#   組合回測（19 段）：權重減半 報酬 12／19 段較好、平均 +1.2pp、回撤平均少 0.6pp；不買（不遞補）13／19、+4.0pp、回撤少 1.1pp
#   → 效果小且各段差很多（2025/11～2026/5 不買 +70→+33%），只標示＋🧺回測持續觀察，不自動套用
# 2026-12-09 🎯 回檔飆股：2017～2026 每年 20 日漲幅前 50 名飆股，起漲時最能和「跌最多前 50」區分的特徵
#   ★ ＝ 高特有波動≥45% ＋ 12-1 月動能≥10% ＋ 短線回檔（近 5 日跌≥8% 或 布林位置≤20%）：飆股率 7.2%（基準 1.25%）、20 日平均 +2.9%、超額 +1.4
#   ★★＝ ★ ＋ VIX≥25 或大盤跌破 60 日線：飆股率 9.7%（7.8 倍）、暴跌（20 日≤−20%）6.2%（F 組合 11.3%）、勝率 61.8%、平均 +6.2%、超額 +3.1；前後半段都成立
#   每月挑 5 檔（沒有就空手）10 年：★ 年化 +9.6%／平均回撤 −68%（不建議）；★★ +16.7%／−29%（只有 26% 的日子有標的）
#   放進 🧭（空頭時現金改買★★、或★★出現拿 20% 買）只多 +0.3～+1.3pp，2008 型崩盤風險未驗證 → 只標示、不放進配置
def pullback_moon_raw(get):
    """get(欄位) → (★ Series, ★★ Series)"""
    pb1 = ((get('ivol60') >= 45) & (get('rs12_1') >= 10) & ((get('drop5') <= -8) | (get('bbPos') <= 20))).fillna(False)
    fear = ((get('vix') >= 25) | (get('benchmarkAbove60') == 0)).fillna(False)
    return pb1, pb1 & fear


def risky_mask_raw(get):
    """get(欄位) → Series；回傳 bool Series"""
    lot, hb, mw = get('max1d20') >= 10, get('beta60') > 1.5, get('rs12_1') <= -20
    rs, fcf, gap, hv = get('relStrength20') >= 10, get('fcfYld') < 0, get('gapUp3') == 1, get('ivol60') >= 60
    return ((lot & hb) | (hb & mw) | (rs & fcf) | (fcf & gap) | (hv & hb)).fillna(False)


def factor_weak_mask(d):
    """→ (Series bool：要排除, 說明)"""
    h = pd.to_numeric(d.get('_hi52'), errors='coerce') if '_hi52' in d.columns else pd.Series(np.nan, index=d.index)
    b = pd.to_numeric(d.get('_beta'), errors='coerce') if '_beta' in d.columns else pd.Series(np.nan, index=d.index)
    m = pd.to_numeric(d.get('_max1d'), errors='coerce') if '_max1d' in d.columns else pd.Series(np.nan, index=d.index)
    return (h >= -5).fillna(False) | (b < 0.8).fillna(False) | (m < 3).fillna(False)


# 2026-12-08 選股範圍（19 段 2017～2026 回測，全期約年化／平均回撤／最差回撤）：
#   全市場（現行）+23.8%／−12.3%／−31.1%
#   全市場、排除⚠️高風險（由下一名遞補）+27.9%／−10.2%／−28.4%（報酬 12／19 段較好、回撤 14／19 段較小）
#   只從 S&P500＋Nasdaq-100 選 +26.3%／−8.8%／−25.6%（報酬 9／19、回撤 16／19）⚠️用「目前」成分股回測，有存活者偏差，實際會差一些
#   組合B 搭配：現行 +21.4%／−9.5%；新1 +23.2%／−8.6%；S&P＋NDX +22.4%／−8.1%（最差 −23.7%）
#   只從 Nasdaq-100 選（2026-12-08）：前10 +23.5%／−9.3%／−27.8%；前5 +30.0%／−10.5%／−26.6%（12／19 段勝 QQQ）；2022 空頭最慘（2021/12～22/5 −47%，QQQ −45%）
#     ⚠️ 舊回測檔只有約一半股票，每天只有 30～44 檔 NDX 成分股可選，而且用目前成分股（存活者偏差）
FACTOR_UNIVS = ('全市場（現行）', '全市場・排除⚠️高風險', 'S&P500＋Nasdaq-100 內', 'Nasdaq-100 內（QQQ成分股）')


def factor_picks(df, n=FACTOR_N, regime='正常', excl_weak=FACTOR_WEAK_EXCL, univ=FACTOR_UNIVS[0]):
    """2026-11-20 美股每月因子選股（台股 B方案那種追短線強勢在美股無效，改用中期動能＋財報品質）：
    分數＝「半年動能（6-1月勝大盤）」百分位 與「應計比率低（獲利來自現金）」百分位 的平均，取前 n 檔、等比、每月換一次。
    兩段樣本外驗證（規則先在 2017–19 找到、再拿 2022–26 驗證，沒改參數）：20檔 年化 29.6%／22.3%（同股票池等權 14.1%／11.2%），
    最大回撤 −21%／−37%；10檔回撤太深（−43%）、45檔報酬較低；加 ROE 或「只買有命中」都變差；但排除 S2／W42／S7 三組追高組合，兩段回撤都變小、報酬不變（見 FACTOR_CHASE_COMBOS）。
    🔻動能回檔＝中期強勢（12-1月勝大盤≥20%）且（近5日跌≥8% 或 布林位置≤20%）：之後60日超額兩段約 +2～+6%，換股時可優先買，但不單獨當選股條件。
    排名是在「這次分析的股票」裡算，股票池要夠大（全美股A／B），也要勾「💎 財報品質」才有應計比率"""
    if df is None or not len(df) or '_rs6' not in df.columns:
        return None, 0
    d = df.copy()
    r6 = pd.to_numeric(d['_rs6'], errors='coerce')
    ac = pd.to_numeric(d['_accr'], errors='coerce').clip(-100, 100) if '_accr' in d.columns else pd.Series(np.nan, index=d.index)
    d = d[r6.notna()]
    if not len(d):
        return None, 0
    n_ac = int(ac.loc[d.index].notna().sum())
    z6 = r6.loc[d.index].rank(pct=True)
    za = (-ac.loc[d.index]).rank(pct=True).fillna(0.5)
    d['因子分數'] = ((z6 + za) / 2 * 100).round(1)
    d['半年動能(勝大盤pp)'] = r6.loc[d.index].round(1)
    d['應計比率%'] = ac.loc[d.index].round(1)
    r12 = pd.to_numeric(d.get('_rs12'), errors='coerce')
    dp = pd.to_numeric(d.get('_drop5'), errors='coerce')
    bp = pd.to_numeric(d.get('_bbpos'), errors='coerce')
    d['🔻動能回檔'] = np.where((r12 >= 20) & ((dp <= -8) | (bp <= 20)), '🔻', '')
    d['⚠️飆股過熱'] = np.where(factor_overheat(df).reindex(d.index).fillna(False), '⚠️', '')   # 2026-11-21 只標記
    d['🚀修正期強勢'] = np.where(d['_rocket'].fillna(False).astype(bool), '🚀', '') if '_rocket' in d.columns else ''
    d['F分數'] = [fscore_tag(a, b) for a, b in zip(d.get('_fs', pd.Series(None, index=d.index)), d.get('_fsp', pd.Series(None, index=d.index)))]
    _m = {'max1d20': '_max1d', 'beta60': '_beta', 'rs12_1': '_rs12', 'relStrength20': '_rs20', 'fcfYld': '_fcfy', 'gapUp3': '_gap3', 'ivol60': '_vol'}
    _gt = lambda f: pd.to_numeric(d[_m[f]], errors='coerce') if _m[f] in d.columns else pd.Series(np.nan, index=d.index)
    d['⚠️高風險'] = np.where(risky_mask_raw(_gt), '⚠️', '')   # 2026-12-08 只標示（可考慮權重減半）
    if univ == FACTOR_UNIVS[1]:
        d = d[d['⚠️高風險'] != '⚠️']
    elif univ == FACTOR_UNIVS[2]:
        d = d[d['股票'].astype(str).str.upper().isin(set(SP500_LIST) | set(NASDAQ100_LIST))]
    elif univ == FACTOR_UNIVS[3]:
        d = d[d['股票'].astype(str).str.upper().isin(set(NASDAQ100_LIST))]
    d.attrs['f_applied'] = False
    if FACTOR_F_MIN and regime == '正常' and '_fs' in d.columns:   # 2026-11-22 F≥6 門檻（急跌／V反彈時暫停）
        _fsv = pd.to_numeric(d['_fs'], errors='coerce')
        if _fsv.notna().mean() >= 0.3:   # 沒勾💎財報品質（多數沒有 F 分數）就不套用
            d = d[_fsv >= FACTOR_F_MIN]
            d.attrs['f_applied'] = True
    if '_chase' in d.columns:   # 2026-11-20 排除追高擁擠組合（S2／W42／S7）
        d = d[~d['_chase'].fillna(False).astype(bool)]
    d.attrs['weak_n'] = 0
    if excl_weak:   # 2026-12-08 排除近高點／低Beta／平淡
        _wm = factor_weak_mask(d)
        d.attrs['weak_n'] = int(_wm.sum())
        d = d[~_wm]
    d = d.sort_values('因子分數', ascending=False)
    if FACTOR_SEC_CAP and '_sec' in d.columns:   # 2026-11-22 同類股最多5檔（沒有類股資料的不限）
        _cnt, _keep = {}, []
        for _i, _sv in zip(d.index, d['_sec'].fillna('').astype(str)):
            if _sv and _cnt.get(_sv, 0) >= FACTOR_SEC_CAP:
                continue
            _cnt[_sv] = _cnt.get(_sv, 0) + 1
            _keep.append(_i)
        d = d.loc[_keep]
    _fa, _wn = d.attrs.get('f_applied', False), d.attrs.get('weak_n', 0)
    d = d.head(n)
    d.attrs['f_applied'], d.attrs['weak_n'] = _fa, _wn
    d['權重%'] = round(100 / max(len(d), 1), 1)
    d.insert(0, '排名', range(1, len(d) + 1))
    return d, n_ac


def monthly_picks(df, n=None):
    """2026-11-03 投資組合模擬（三組樣本、每20個交易日換股、扣0.2%成本）最穩的規則：
    主力＝命中 S 或 W、排除⚠️（毛利率年減／近20日平淡／2026-11-06 加：中期弱勢 12-1月輸大盤≥20%），依多方力道取前 n 檔；保守＝營運雙優（毛利率年增＋EPS大幅優於預期）依多方力道取前 n 檔"""
    n = n or PICK_N
    if df is None or not len(df) or '_sw' not in df.columns:
        return None, None
    main, _ = mark_star(df[df['_sw'] & ~df['_warn']].sort_values('多方力道', ascending=False))
    main = main.head(n)
    safe = df[df['_dual']].sort_values('多方力道', ascending=False).head(n)
    return main, safe


def summary_frame(results, extras_flags, K, live=None):
    ensure_flagsets(results)
    recs = []
    for r in results:
        b, info = r['bars'], r['info']
        e = b.n - 1
        last_c = b.close[e]
        prev_c = b.close[e - 1] if e >= 1 else last_c
        chg = (last_c - prev_c) / prev_c * 100 if prev_c else 0
        dm, sig, pb, pt = info['dm'], info['sig'], info['pb'], info['pt']
        bbw = (b.bbU[e] - b.bbL[e]) / last_c * 100 if (b.bbU[e] is not None and last_c) else None
        combo_tag = ''
        if sig['isBreakout']:
            combo_tag = '🚀 強勢突破盤'
        elif sig['isPullbackRebound']:
            combo_tag = '🎯 跌深反彈盤'
        kd = info['sig']['kdjState'] or ''
        vps, prof = info['vps'], info['prof']
        vp_txt = ''
        if prof:
            vp_txt = f"POC {prof['pocPrice']:.1f}（{prof['pocLow']:.1f}~{prof['pocHigh']:.1f}）"
        vp_sig = ''
        if vps['sigType']:
            vp_sig = ('🟢 ' if vps['signal'] == 'buy' else '🔴 ') + vps['detail'].split('：')[0]
        pnames = [('🔥' if x['justBroke'] else '') + x['name'] for x in pt['results']
                  if (x['breakout'] if pt['anyBreakout'] else x['formed'])]
        pt_icon = '🔥' if pt['anyJustBroke'] else ('✅' if pt['anyBreakout'] else ('🕒' if pt['anyFormed'] else '－'))
        mp = matched_combos(r['row'], K['PINNED_COMBOS'])
        mm = matched_combos(r['row'], K['MOONSHOT_COMBOS'])
        ms = matched_combos(r['row'], K['STOCK_PICK_COMBOS'])
        rec = {
            '類股': r.get('industry') or '', '股票': r['stockId'], '名稱': r['name'] + top30_tags(r['row']) + (' 🔴即時' if r.get('realtime') else ''),
            '多方力道': r['total'], '評等': score_label(r['total']),
            '+DI': dm['plusDI'], '-DI': dm['minusDI'], 'ADX': dm['adx'], 'ADXR': dm['adxr'],
            '布林位置%': sig['bbPos'], '布林寬度%': bbw,
            'MACD狀態': (sig['macdState'] or '') + (('　' + combo_tag) if combo_tag else ''),
            'KDJ狀態': kd, 'RS(vs SPY)%': info['rs'], '量比': info['vr'],
            '分價量表(POC)': vp_txt, '分價訊號': vp_sig,
            '成交量': b.volume[e], '漲跌幅%': chg, '收盤': last_c,
        }
        if extras_flags.get('pe'):
            p = r.get('peRange')
            rec['P/E'] = p['current'] if p else None
            rec['P/E區間'] = f"{p['min']:.1f}~{p['max']:.1f}" if p else ('⚠️ 讀取失敗' if r.get('peRangeErr') else '無資料')
        rw_ = r['row']
        if isnum(rw_.get('revSurprise')) and isnum(rw_.get('earnDays')) and rw_['earnDays'] <= 63:
            rec['營收驚喜%'] = round(rw_['revSurprise'], 1)
        # 2026-10-30 交叉驗證：低波動／近20日平淡三份樣本都跑輸（⚠️避開）；高波動飆股率約3倍但超額報酬不穩（🎲彩券，不加分）
        vsig = []
        if (isnum(rw_.get('ivol60')) and rw_['ivol60'] <= 30) or (isnum(rw_.get('max1d20')) and rw_['max1d20'] < 3):
            vsig.append('⚠️平淡')
        if (isnum(rw_.get('ivol60')) and rw_['ivol60'] >= 60) or (isnum(rw_.get('max1d20')) and rw_['max1d20'] >= 10):
            vsig.append('🎲彩券')
        rec['波動訊號'] = ' '.join(vsig)
        if extras_flags.get('ev'):
            rec['流通股數1年%'] = round(rw_['shsChg1y'], 1) if isnum(rw_.get('shsChg1y')) else None
            rec['近30日升/降評'] = f"↑{int(rw_['gUp30'])} ↓{int(rw_['gDn30'])}" if isnum(rw_.get('gUp30')) else '無資料'
            rec['近90日內部人買進'] = (f"{int(rw_['insBuyN90'])}人 ${rw_['insBuyVal90'] / 1e6:.2f}M" if rw_['insBuyN90'] else '0') if isnum(rw_.get('insBuyN90')) else '無資料'
        if extras_flags.get('fq'):
            f1 = lambda k, d=1: round(rw_[k], d) if isnum(rw_.get(k)) else None
            rec['P/E(近四季)'] = f1('pe') if rw_.get('peLoss') != 1 else '虧損'
            rec['P/E近3年百分位'] = f1('pePct', 0)
            rec['ROE%'] = f1('roe')
            rec['毛利率年增pp'] = f1('gmYoY')
            rec['FCF殖利率%'] = f1('fcfYld')
            rec['應計比率%'] = f1('accr')
            # 2026-11-03 兩批股票交叉驗證：單獨「毛利率年增」在新股票上最近一年失效 → 不打勾；
            # 「毛利率年增＋EPS大幅優於預期」兩批都成立（+0.66%／新股票 +0.52%）；S選股型＋毛利率年增 超額約多 1%；
            # 毛利率年減、EPS優於但毛利率年減 兩批都跑輸 → 警示；虧損／FCF為負／低ROE 飆股率2～3倍但跌>10%約兩成
            fs = []
            gy = rw_.get('gmYoY') if isnum(rw_.get('gmYoY')) else None
            es_ok = isnum(rw_.get('epsSurprise')) and isnum(rw_.get('earnDays')) and rw_['earnDays'] <= 63
            es = rw_['epsSurprise'] if es_ok else None
            if gy is not None and gy >= 2 and es is not None and es >= 10:
                fs.append('✅✅營運雙優')
            if gy is not None and gy >= 2 and ms:
                fs.append('⭐S＋毛利率年增')
            if gy is not None and gy <= -2:
                fs.append('⚠️EPS優於但毛利率年減' if (es is not None and es > 0) else '⚠️毛利率年減')
            if rw_.get('peLoss') == 1 or (isnum(rw_.get('fcfYld')) and rw_['fcfYld'] < 0) or (isnum(rw_.get('roe')) and rw_['roe'] < 5):
                fs.append('🎲' + ('虧損' if rw_.get('peLoss') == 1 else 'FCF為負' if (isnum(rw_.get('fcfYld')) and rw_['fcfYld'] < 0) else '低ROE'))
            rec['財報訊號'] = ' '.join(fs)
            if not any(isnum(rw_.get(k)) for k in ('pe', 'roe', 'gmYoY', 'fcfYld')) and r.get('fqErr'):
                rec['ROE%'] = '⚠️ 讀取失敗'
        if extras_flags.get('pt'):
            pi = r.get('ptInfo') or {}
            up = pi.get('ptUpside')
            rec['目標價上檔空間%'] = round(up, 1) if up is not None else None
            rec['目標價(平均)'] = round(r['bars'].close[-1] * (1 + up / 100), 2) if up is not None else None
            rec['近90日機構數'] = pi.get('ptFirms90')
            rec['近30日目標價調整'] = (('+' if pi['ptRevNet30'] > 0 else '') + str(pi['ptRevNet30'])) if pi.get('ptRevNet30') is not None else (
                '（共識）' if pi.get('src') == '共識' else ('⚠️ 讀取失敗' if r.get('ptErr') else '無資料'))
        if extras_flags.get('rev'):
            rv = r.get('revRange')
            rec['營收YoY%(最新季)'] = rv[-1]['yoy'] if rv else None
            rec['營收YoY(近3季)'] = '　'.join(f"Q{m['quarter']} {fnum(m['yoy'])}%" for m in rv) if rv else '無資料'
            rec['營收QoQ%(最新季)'] = rv[-1]['qoq'] if rv else None
        if extras_flags.get('pxyoy'):
            py_ = r.get('priceYoYRange')
            rec['均價YoY%(最新季)'] = py_[-1]['yoy'] if py_ else None
        if extras_flags.get('rev') and extras_flags.get('pxyoy'):
            rec['YoY乖離度(近3季合計)pp'] = div_3q_total(r)
        if extras_flags.get('sector'):
            rec['類股'] = (r.get('sector') or '') + (f"({SECTOR_ETF_MAP.get(r.get('sector') or '', '')})" if r.get('sector') else '')
            rec['類股站上20/60MA'] = ('／'.join('站上' if v == 1 else ('跌破' if v == 0 else '--')
                                                for v in (r['row'].get('sectorAbove20'), r['row'].get('sectorAbove60'))))
        rec['回後買上漲'] = '✅ 符合進場' if pb['allPass'] else f"❌ {pb['requiredPassed']}/{pb['requiredTotal']}"
        rec['型態確認'] = pt_icon + ' ' + ('、'.join(pnames) if pnames else '無')
        def _t(c, kind):
            bt = best_t(combo_stats(c, kind, K, live))
            return f'(t{bt:.1f})' if bt is not None else ''
        rec['選股型命中'] = ' '.join(f'S{i + 1}' + _t(K['STOCK_PICK_COMBOS'][i], 'S') for i in ms)
        if ms and isnum(r['row'].get('ptRevNet30')) and r['row']['ptRevNet30'] < 0:   # 回測：S命中但近30日目標價下調，超額 1.82%→0.56%
            rec['選股型命中'] += ' ⚠️目標價下調'
        rec['指定組合命中'] = ' '.join([f'#{i + 1}' + ('⏱' if is_timing_combo(K['PINNED_COMBOS'][i]) else '')
                                    + _t(K['PINNED_COMBOS'][i], '#') for i in mp]
                                   + [f'M{i + 1}' + _t(K['MOONSHOT_COMBOS'][i], 'M') for i in mm])
        mw = matched_combos(r['row'], K.get('BT_WIN_COMBOS', []))
        mf = matched_combos(r['row'], K.get('BT_HOT_COMBOS', []))

        def _short(idxs, code, lst, kind, key):
            st_list = [(i, combo_stats(lst[i], kind, K, live)) for i in idxs]
            if kind == 'W':
                st_list.sort(key=lambda x: -(best_t(x[1]) or 0))
                txt = [f'{code}{i + 1}' + ('⏱' if is_timing_combo(lst[i]) else '') + (f'(t{best_t(s_):.1f})' if best_t(s_) is not None else '')
                       for i, s_ in st_list[:BT_HIT_SHOW]]
            else:
                st_list.sort(key=lambda x: -max([v for v in x[1]['moon'].values() if v is not None] or [0]))
                txt = [f'{code}{i + 1}(' + str(max([v for v in s_['moon'].values() if v is not None] or [0])) + '%)'
                       for i, s_ in st_list[:BT_HIT_SHOW]]
            more = len(idxs) - BT_HIT_SHOW
            return ' '.join(txt) + (f' +{more}' if more > 0 else '')
        rec['回測高勝率命中'] = _short(mw, 'W', K.get('BT_WIN_COMBOS', []), 'W', 'win')
        rec['回測飆股命中'] = _short(mf, 'F', K.get('BT_HOT_COMBOS', []), 'F', 'moon')
        # 2026-11-01 最高勝率／最高飆股率：只用三年回測驗證過的清單（勝率＝S、W；飆股率＝F），取 20 日（沒有就取各天期最高）
        # 2026-11-03 本月建議組合用：S 或 W 命中、⚠️（毛利率年減≥2pp 或 近20日最大單日漲幅<3%）、營運雙優
        _rw = r['row']
        _gy = _rw.get('gmYoY') if isnum(_rw.get('gmYoY')) else None
        _es = _rw.get('epsSurprise') if (isnum(_rw.get('epsSurprise')) and isnum(_rw.get('earnDays')) and _rw['earnDays'] <= 63) else None
        rec['_sw'] = bool(ms or mw)
        rec['⚠️高回撤'] = '⚠️' + '／'.join(high_dd_hits(_rw)) if high_dd_hits(_rw) else ''   # 2026-11-09
        rec['🎯高勝率'] = '🎯' + '／'.join(stable_win_hits(_rw)) if stable_win_hits(_rw) else ''   # 2026-11-09
        rec['S+W命中數'] = len(ms) + len(mw)   # 2026-11-09 ⭐精選5 用
        rec['_vol'] = _rw.get('ivol60') if isnum(_rw.get('ivol60')) else None
        rec['_max1d'] = _rw.get('max1d20') if isnum(_rw.get('max1d20')) else None   # 2026-12-08 因子選股排除「平淡」
        for _k, _f in (('_rs20', 'relStrength20'), ('_fcfy', 'fcfYld'), ('_gap3', 'gapUp3')):   # 2026-12-08 ⚠️高風險標示
            rec[_k] = _rw.get(_f) if isnum(_rw.get(_f)) else None
        rec['_b60'] = _rw.get('benchmarkAbove60')
        _p1, _p2 = pullback_moon_raw(lambda f: pd.Series([_rw.get(f) if isnum(_rw.get(f)) else np.nan], dtype=float))   # 2026-12-09
        rec['🎯回檔飆股'] = '🎯🎯' if bool(_p2.iloc[0]) else ('🎯' if bool(_p1.iloc[0]) else '')
        rec['_beta'] = _rw.get('beta60') if isnum(_rw.get('beta60')) else None   # 2026-12-05 📏股價預估區間
        rec['_vix'] = _rw.get('vix') if isnum(_rw.get('vix')) else None
        rec['_chase'] = bool(matched_combos(_rw, FACTOR_CHASE_COMBOS))   # 2026-11-20 因子選股排除追高組合
        try:   # 2026-11-21 ⚠️飆股過熱：近60日漲幅、CMF、+DI、近3日量能比
            _bc = r['bars'].close
            rec['_p60'] = (_bc[-1] / _bc[-61] - 1) * 100 if len(_bc) > 61 and _bc[-61] > 0 else None
        except Exception:  # noqa
            rec['_p60'] = None
        for _k, _f in (('_cmf', 'cmf20'), ('_pdi', 'plusDI'), ('_v3', 'vol3Ratio')):
            rec[_k] = _rw.get(_f) if isnum(_rw.get(_f)) else None
        rec['_rocket'] = rocket_flag(_rw, r.get('bars'))   # 2026-11-21 🚀修正期強勢股
        rec['_sec'] = r.get('sector') or (_ind_load().get(r['stockId']) or ['', ''])[0] or ''   # 2026-11-22 同類股上限用
        rec['_fs'] = _rw.get('fscore') if isnum(_rw.get('fscore')) else None   # 2026-11-22 F 分數（只標記）
        rec['_fsp'] = _rw.get('fscorePrev') if isnum(_rw.get('fscorePrev')) else None
        for _k, _f in (('_rs6', 'rs6_1'), ('_rs12', 'rs12_1'), ('_accr', 'accr'), ('_drop5', 'drop5'), ('_bbpos', 'bbPos'), ('_hi52', 'high52Dist')):   # 2026-11-20 每月因子選股
            rec[_k] = _rw.get(_f) if isnum(_rw.get(_f)) else None
        # 2026-11-06：再排除「中期弱勢（12-1月輸大盤≥20%）」— V／Y／Q 三樣本疊在 S／W 上超額≈0，排除後組合年化 18.7→24.7%、23.9→26.4%、29.6→31.2%，回撤也都變小
        rec['_warn'] = bool((_gy is not None and _gy <= -2) or (isnum(_rw.get('max1d20')) and _rw['max1d20'] < 3)
                            or (isnum(_rw.get('rs12_1')) and _rw['rs12_1'] <= -20))
        rec['_dual'] = bool(_gy is not None and _gy >= 2 and _es is not None and _es >= 10)
        rec['最高勝率%'], rec['_winBy'] = _best_stat([('S', K['STOCK_PICK_COMBOS'], ms), ('W', K.get('BT_WIN_COMBOS', []), mw)], 'win', K, live)
        rec['最高飆股率%'], rec['_moonBy'] = _best_stat([('F', K.get('BT_HOT_COMBOS', []), mf)], 'moon', K, live)
        rec['飆股率筆數'] = moon_n(rec['_moonBy'], K, live)   # 2026-12-09
        rec['命中數'] = len(ms) + len(mp) + len(mm)
        # 命中類別數：S/#/M/W/F 五類中命中幾類（同類多個組合常共用同一訊號，類別數比總命中數更能反映訊號強弱）
        rec['命中類別數'] = sum(1 for x in (ms, mp, mm, mw, mf) if x)
        rec['組合型態'] = combo_style(ms, mp, mm, mw, mf)
        _reg = market_regime(r['row'])
        rec['大盤適用'], rec['_regOk'], rec['_regBad'] = regime_fit(
            [('S', K['STOCK_PICK_COMBOS'], ms), ('#', K['PINNED_COMBOS'], mp), ('M', K['MOONSHOT_COMBOS'], mm),
             ('W', K.get('BT_WIN_COMBOS', []), mw), ('F', K.get('BT_HOT_COMBOS', []), mf)], _reg, K)
        rec['財報日'] = earnings_label(r.get('earnings'))
        rec['_pbPass'] = pb['allPass']
        rec['_pt'] = 'justbreak' if pt['anyJustBroke'] else ('breakout' if pt['anyBreakout'] else ('forming' if pt['anyFormed'] else 'none'))
        recs.append(rec)
    df = pd.DataFrame(recs)
    if not len(df):
        return df
    # 欄位順序：股票、名稱之後依序放 股價、漲跌幅%、選股型命中、指定組合命中、型態確認；不顯示 評等、命中數、+DI/-DI/ADX/ADXR
    df = df.rename(columns={'收盤': '股價'}).drop(columns=['評等', '命中數', '+DI', '-DI', 'ADX', 'ADXR'], errors='ignore')
    mark_top(df)
    front = ['類股', '股票', '名稱', '🏅標示', '股價', '漲跌幅%', '最高勝率%', '最高飆股率%', '飆股率筆數', '🎯回檔飆股', '命中類別數', '組合型態', '大盤適用', '選股型命中', '指定組合命中', '回測高勝率命中', '回測飆股命中', '型態確認', '財報日']
    return df[[c for c in front if c in df.columns] + [c for c in df.columns if c not in front]]


def _xl_col(i):
    """0 → A, 25 → Z, 26 → AA"""
    s = ''
    i += 1
    while i:
        i, r = divmod(i - 1, 26)
        s = chr(65 + r) + s
    return s


def _auto_widths(df):
    out = []
    for c in df.columns:
        vals = [str(c)] + [str(v) for v in df[c].tolist()[:2000]]
        out.append(min(max(max(len(x) for x in vals) + 2, 8), 40))
    return out


def _xlsx_builtin(sheets, widths=None, wrap=False):
    """沒有 openpyxl／xlsxwriter 時的備援：用標準函式庫 zipfile 直接產生 .xlsx（Excel 可正常開啟）"""
    import zipfile
    from xml.sax.saxutils import escape

    sa = ' s="1"' if wrap else ''

    def cell(ref, v):
        if v is None or (isinstance(v, float) and (math.isnan(v) or math.isinf(v))):
            return ''
        if isinstance(v, (bool, np.bool_)):
            return f'<c r="{ref}" t="b"><v>{int(v)}</v></c>'
        if isinstance(v, (int, float, np.integer, np.floating)):
            return f'<c r="{ref}"{sa}><v>{v}</v></c>'
        txt = re.sub(r'[\x00-\x08\x0b\x0c\x0e-\x1f]', '', escape(str(v)))
        return f'<c r="{ref}" t="inlineStr"{sa}><is><t xml:space="preserve">{txt}</t></is></c>'

    bio = io.BytesIO()
    with zipfile.ZipFile(bio, 'w', zipfile.ZIP_DEFLATED) as z:
        names = [str(n)[:31] for n, _ in sheets]
        z.writestr('[Content_Types].xml',
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
                   '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
                   '<Default Extension="xml" ContentType="application/xml"/>'
                   '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
                   '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
                   + ''.join(f'<Override PartName="/xl/worksheets/sheet{i + 1}.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
                             for i in range(len(sheets))) + '</Types>')
        z.writestr('_rels/.rels',
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
                   '</Relationships>')
        z.writestr('xl/workbook.xml',
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
                   'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships"><sheets>'
                   + ''.join(f'<sheet name="{escape(n)}" sheetId="{i + 1}" r:id="rId{i + 1}"/>' for i, n in enumerate(names))
                   + '</sheets></workbook>')
        z.writestr('xl/_rels/workbook.xml.rels',
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
                   + ''.join(f'<Relationship Id="rId{i + 1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet{i + 1}.xml"/>'
                             for i in range(len(sheets)))
                   + f'<Relationship Id="rId{len(sheets) + 1}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
                   '</Relationships>')
        z.writestr('xl/styles.xml',
                   '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                   '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
                   '<fonts count="1"><font><sz val="11"/><name val="Calibri"/></font></fonts>'
                   '<fills count="2"><fill><patternFill patternType="none"/></fill><fill><patternFill patternType="gray125"/></fill></fills>'
                   '<borders count="1"><border><left/><right/><top/><bottom/><diagonal/></border></borders>'
                   '<cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>'
                   '<cellXfs count="2"><xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
                   '<xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0" applyAlignment="1"><alignment wrapText="1" vertical="top"/></xf></cellXfs>'
                   '</styleSheet>')
        for si, (_, df) in enumerate(sheets):
            ws = widths if widths else _auto_widths(df)
            cols = ''.join(f'<col min="{i + 1}" max="{i + 1}" width="{w}" customWidth="1"/>' for i, w in enumerate(ws))
            rows = ['<row r="1">' + ''.join(cell(f'{_xl_col(j)}1', str(c)) for j, c in enumerate(df.columns)) + '</row>']
            for ri, rec in enumerate(df.itertuples(index=False), start=2):
                rows.append(f'<row r="{ri}">' + ''.join(cell(f'{_xl_col(j)}{ri}', v) for j, v in enumerate(rec)) + '</row>')
            z.writestr(f'xl/worksheets/sheet{si + 1}.xml',
                       '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                       '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
                       + (f'<cols>{cols}</cols>' if cols else '') + '<sheetData>' + ''.join(rows) + '</sheetData></worksheet>')
    return bio.getvalue()


def sheets_to_xlsx(sheets, widths=None, wrap=False):
    """[(工作表名, DataFrame), ...] → .xlsx bytes。
    依序嘗試 openpyxl → xlsxwriter → 內建備援（標準函式庫），任何環境都不會因為少裝套件而整頁當掉。
    widths：各欄寬（None＝依內容自動）；wrap：內容自動換行、靠上對齊。"""
    bad = re.compile(r'[\x00-\x08\x0b\x0c\x0e-\x1f]')   # Excel 不接受的控制字元

    def clean(d):
        d = d if isinstance(d, pd.DataFrame) else pd.DataFrame(d)
        d = d.copy()
        for c in d.columns:
            if d[c].dtype == object:
                d[c] = d[c].map(lambda v: bad.sub('', v) if isinstance(v, str) else v)
        return d
    sheets = [(str(n)[:31], clean(d)) for n, d in sheets]
    for engine in ('openpyxl', 'xlsxwriter'):
        try:
            __import__(engine)
        except ImportError:
            continue
        try:
            return _xlsx_with_engine(sheets, engine, widths, wrap)
        except Exception:  # noqa  這個引擎失敗就換下一個，最後用內建備援
            continue
    return _xlsx_builtin(sheets, widths, wrap)


def _xlsx_with_engine(sheets, engine, widths, wrap):
    bio = io.BytesIO()
    with pd.ExcelWriter(bio, engine=engine) as w:
        for name, df in sheets:
            df.to_excel(w, index=False, sheet_name=name)
            ws_ = widths if widths else _auto_widths(df)
            sh = w.sheets[name]
            if engine == 'openpyxl':
                from openpyxl.styles import Alignment
                for i, wd in enumerate(ws_):
                    sh.column_dimensions[_xl_col(i)].width = wd
                if wrap:
                    for row in sh.iter_rows(min_row=2):
                        for c in row:
                            c.alignment = Alignment(wrap_text=True, vertical='top')
            else:
                fmt = w.book.add_format({'text_wrap': True, 'valign': 'top'}) if wrap else None
                for i, wd in enumerate(ws_):
                    sh.set_column(i, i, wd, fmt)
    return bio.getvalue()


def df_to_excel_bytes(df, sheet):
    return sheets_to_xlsx([(sheet, df)])


# ════════════════════════════════════════════════════════════════════
#  AI 分析（OpenAI）
# ════════════════════════════════════════════════════════════════════
AI_SYSTEM = ('你是一位精通美股技術分析的資深操盤手，熟悉DMI趨向指標（+DI／-DI／ADX／ADXR）多方力道評分方法論，'
             '以及朱家泓《技術分析全攻略》的回後買上漲、頭肩底等進場型態判斷，並將此方法論套用於美國股市個股分析。請根據使用者提供的個股技術數據摘要，'
             '用繁體中文給出：1) 整體技術面研判（3-4句） 2) 進場時機與風險提示 3) 綜合建議（積極做多／可考慮／觀望／不建議）。'
             '語氣專業、精簡、避免空泛用詞，並提醒這僅為技術面參考，非投資建議。')


def build_ai_prompt(r):
    b, info = r['bars'], r['info']
    e = b.n - 1
    c, p = b.close[e], b.close[e - 1] if e >= 1 else b.close[e]
    chg = c - p
    chgp = chg / p * 100 if p else 0
    dm, pb, pt = info['dm'], info['pb'], info['pt']
    L = [f"股票：{r['stockId']} {r['name']}",
         f"資料日期：{b.date[e]}　收盤：{c}　漲跌：{chg:+.2f} ({chgp:+.2f}%)",
         f"成交量：{b.volume[e]:.0f}　量比(vs MA20量)：" + (f"{b.volume[e] / b.vm20[e]:.2f}" if b.vm20[e] else 'N/A') + 'x']
    L.append(f"MACD：DIF={b.macd[e]:.2f}　Signal={b.macdSig[e]:.2f}　柱狀={b.macdHist[e]:.2f}"
             + ('（偏多）' if b.macd[e] > b.macdSig[e] else '（偏空）'))
    if b.bbU[e] is not None:
        w = b.bbU[e] - b.bbL[e]
        L.append(f"布林通道：上軌={b.bbU[e]:.2f}　下軌={b.bbL[e]:.2f}　股價位置={((c - b.bbL[e]) / w * 100 if w else 50):.0f}%")
    prof, vps = info['prof'], info['vps']
    if prof:
        L.append(f"分價量表：POC={prof['pocPrice']:.2f}（區間 {prof['pocLow']:.2f}~{prof['pocHigh']:.2f}）"
                 + (f"　訊號：{vps['detail']}" if vps['detail'] else '　無訊號'))
    L += ['', f"【DMI多方力道評分】總分 {r['total']}/100",
          f"+DI={fnum(dm['plusDI'])}　-DI={fnum(dm['minusDI'])}　ADX={fnum(dm['adx'])}　ADXR={fnum(dm['adxr'])}",
          f"方向性 {dm['diPts']:.1f}/50、趨勢強度 {dm['adxPts']:.1f}/30、趨勢動能 {dm['adxrPts']:.1f}/20"]
    bull = [s[0] for s in dm['sigs'] if s[1] == 'bull']
    bear = [s[0] for s in dm['sigs'] if s[1] == 'bear']
    if bull:
        L.append('多頭訊號：' + '、'.join(bull))
    if bear:
        L.append('空頭訊號：' + '、'.join(bear))
    L += ['', f"【回後買上漲 8條件核對】必要條件通過 {pb['requiredPassed']}/{pb['requiredTotal']}" + ('（全數通過）' if pb['allPass'] else ''),
          '', '【型態確認，15種進場型態】']
    for x in pt['results']:
        stt = '🔥剛突破（較前一交易日新增）' if x['justBroke'] else ('✅已突破' if x['breakout'] else ('🕒成形中未突破' if x['formed'] else '－未偵測到'))
        L.append(f"・{x['name']}：{stt}" + (f"（{x['detail']}）" if x['detail'] else ''))
    return '\n'.join(L)


def run_ai(prompt, key, model):
    r = requests.post('https://api.openai.com/v1/chat/completions',
                      headers={'Content-Type': 'application/json', 'Authorization': 'Bearer ' + key},
                      json=dict(model=model, temperature=0.4, max_tokens=900,
                                messages=[{'role': 'system', 'content': AI_SYSTEM}, {'role': 'user', 'content': prompt}]),
                      timeout=90)
    j = r.json()
    if r.status_code != 200:
        raise RuntimeError((j.get('error') or {}).get('message') or f'HTTP {r.status_code}')
    return j['choices'][0]['message']['content']


# ════════════════════════════════════════════════════════════════════
#  圖表
# ════════════════════════════════════════════════════════════════════
LINE_STYLE = {
    'hs': ('#ffd54f', '頭肩底頸線'), 'chs': ('#ff8a65', '複式頭肩底頸線'), 'nb': ('#81c784', 'N字底壓力'),
    'tb': ('#4dd0e1', '三重底壓力'), 'rb': ('#64b5f6', '圓弧底壓力'), 'fb': ('#ba68c8', '一字底整理區間高點'),
    'abc': ('#ff2ecc', 'ABC下降切線起點'), 'channel': ('#ffa726', '上升軌道線'),
    'blackk': ('#e57373', '大量黑K高點'), 'kbp': ('rgba(255,255,255,.85)', 'K線橫盤首日高點'),
}
MARKER_STYLE = {'harami_bear': '#ff8a65', 'harami_bull': '#81c784', 'morning_star': '#4dd0e1', 'evening_star': '#ff5252'}


def draw_chart(r, vp_params):
    import plotly.graph_objects as go
    b0 = r['bars']
    fb, _ = b0.filtered()
    e = fb.n - 1
    x = fb.date
    pt = r['info']['pt']
    shapes, ann = [], []
    for p in pt['results']:
        if not p['formed']:
            continue
        if p['id'] in LINE_STYLE:
            col, lbl = LINE_STYLE[p['id']]
            for k, ln in enumerate([p.get('line'), p.get('line2')]):
                if not ln or ln[0] < 0 or ln[0] >= fb.n:
                    continue
                i1, p1, sl = ln
                shapes.append(dict(type='line', xref='x', yref='y', x0=x[i1], y0=p1, x1=x[e], y1=p1 + sl * (e - i1),
                                   line=dict(color=col, width=2 if k == 0 else 1.3, dash='solid' if p['breakout'] else 'dash')))
                if k == 0:
                    ann.append(dict(x=x[i1], y=p1, text=lbl, showarrow=True, arrowhead=2, arrowcolor=col,
                                    font=dict(color=col, size=10), ax=-10, ay=-30))
                    if p['breakout']:
                        ann.append(dict(x=x[e], y=fb.close[e], text='★ 突破' + p['name'], showarrow=True, arrowhead=2,
                                        arrowcolor=col, font=dict(color=col, size=11), ax=10, ay=-35))
        elif p['id'] in MARKER_STYLE and p.get('marker'):
            mi, mp_, dr, lb = p['marker']
            if 0 <= mi < fb.n:
                col = MARKER_STYLE[p['id']]
                ann.append(dict(x=x[mi], y=mp_, text=('★ ' if p['breakout'] else '') + lb, showarrow=True, arrowhead=2,
                                arrowcolor=col, font=dict(color=col, size=11), ax=0, ay=-32 if dr == 'up' else 32))
    prof = r['info']['prof']
    if prof:
        x0 = x[max(0, e + 1 - vp_params['lookback'])]
        shapes.append(dict(type='rect', xref='x', yref='y', x0=x0, x1=x[e], y0=prof['pocLow'], y1=prof['pocHigh'],
                           fillcolor='rgba(255,215,0,.10)', line=dict(width=0)))
        shapes.append(dict(type='line', xref='x', yref='y', x0=x0, x1=x[e], y0=prof['pocPrice'], y1=prof['pocPrice'],
                           line=dict(color='#ffd700', width=1.2, dash='dot')))
        ann.append(dict(x=x[e], y=prof['pocPrice'], text=f"POC {prof['pocPrice']:.1f}", showarrow=False,
                        xanchor='left', font=dict(color='#ffd700', size=10)))
    zz = fb.zigzag(e)
    vc = ['#ef5350' if fb.close[i] >= fb.open[i] else '#26a69a' for i in range(fb.n)]
    hc = ['#ef5350' if (fb.macdHist[i] or 0) >= 0 else '#26a69a' for i in range(fb.n)]
    fig = go.Figure([
        go.Candlestick(x=x, open=fb.open, high=fb.high, low=fb.low, close=fb.close, name='K線',
                       increasing=dict(line=dict(color='#ef5350'), fillcolor='#ef5350'),
                       decreasing=dict(line=dict(color='#26a69a'), fillcolor='#26a69a')),
        go.Scatter(x=x, y=fb.ma5, name='MA5', line=dict(color='#ffeb3b', width=1.2)),
        go.Scatter(x=x, y=fb.ma10, name='MA10', line=dict(color='#ff9800', width=1.2)),
        go.Scatter(x=x, y=fb.ma20, name='MA20', line=dict(color='#2196f3', width=1.2)),
        go.Scatter(x=x, y=fb.ma60, name='MA60', line=dict(color='#9c27b0', width=1.2)),
        go.Scatter(x=[x[p[0]] for p in zz], y=[p[1] for p in zz], name='轉折波', mode='lines+markers',
                   line=dict(color='#00e5ff', width=1.8), marker=dict(size=5, color='#00e5ff')),
        go.Scatter(x=x, y=fb.bbU, name='BB上軌', line=dict(color='rgba(100,200,255,.4)', width=1, dash='dot'), showlegend=False),
        go.Scatter(x=x, y=fb.bbL, name='BB下軌', line=dict(color='rgba(100,200,255,.4)', width=1, dash='dot'),
                   fill='tonexty', fillcolor='rgba(100,200,255,.04)', showlegend=False),
        go.Bar(x=x, y=fb.volume, marker_color=vc, name='成交量', opacity=.7, yaxis='y2'),
        go.Scatter(x=x, y=fb.vm20, name='量MA20', line=dict(color='#ff9800', width=1.5), yaxis='y2'),
        go.Bar(x=x, y=fb.macdHist, marker_color=hc, name='MACD柱', opacity=.8, yaxis='y3'),
        go.Scatter(x=x, y=fb.macd, name='MACD', line=dict(color='#2196f3', width=1.5), yaxis='y3'),
        go.Scatter(x=x, y=fb.macdSig, name='Signal', line=dict(color='#ff9800', width=1.5), yaxis='y3'),
    ])
    fig.update_layout(
        title=dict(text=f"{r['stockId']} {r['name']} 技術分析圖", font=dict(size=14)),
        template='plotly_dark', paper_bgcolor='rgba(10,14,26,1)', plot_bgcolor='rgba(15,20,35,1)',
        height=680, margin=dict(l=50, r=130, t=45, b=25), shapes=shapes, annotations=ann,
        xaxis=dict(rangeslider=dict(visible=False), gridcolor='rgba(255,255,255,.04)', type='category',
                   nticks=12, anchor='free', position=0),
        yaxis=dict(domain=[0.42, 1], gridcolor='rgba(255,255,255,.04)'),
        yaxis2=dict(domain=[0.22, 0.40], gridcolor='rgba(255,255,255,.04)'),
        yaxis3=dict(domain=[0, 0.20], gridcolor='rgba(255,255,255,.04)'),
        legend=dict(orientation='v', x=1.01, y=1, xanchor='left', bgcolor='rgba(0,0,0,0)', font=dict(size=10)),
    )
    return fig


# ════════════════════════════════════════════════════════════════════
#  批次分析主流程（Streamlit 與每日排程共用）
# ════════════════════════════════════════════════════════════════════
def batch_analyze(stocks, token, days, use_rt, ex_flags, vpp, delay=0.3, log=None, progress=None, names=None, mkt=True):
    log = log or (lambda m: None)
    try:
        bm = fetch_benchmark(token, max(days, LONG_HISTORY_DAYS))   # 中期動能（12-1月）需要約一年的大盤資料
    except Exception as ex:  # noqa
        bm = None
        log(f'⚠️ 抓不到大盤(SPY)資料，相對強弱／大盤濾網這次不會出現：{ex}')
    if ex_flags.get('sector'):
        reset_sector_cache()
    vx_live = fetch_vix(token, 400)   # VIX：大盤面板顯示＋VIX 條件（整批一次）
    try:
        earn_cal = fetch_earnings_calendar(token)
    except Exception as ex:  # noqa
        earn_cal = None
        log(f'⚠️ 財報行事曆讀取失敗，改為逐檔查詢財報日：{ex}')
    results = []
    for i, sid in enumerate(stocks):
        try:
            rows_full = fetch_price(sid, token, max(days, 1150 if ex_flags.get('fq') else LONG_HISTORY_DAYS))   # P/E 近3年位階要約3年股價
            rt = False
            if use_rt:
                rows_full, rt = merge_realtime_quote(rows_full, fetch_quote(sid, token))
            rows = trim_rows(rows_full, days)
            bl = Bars(rows_full)
            tech = tech_extras(bl, bl.n - 1)
            tech.update(mid_momentum(bl, bl.n - 1, bm))
            try:   # 財報歷史：算財報驚喜／財報跳空，也順便取得下一次財報日
                ehist = fetch_earnings_hist(sid, token)
            except Exception:  # noqa
                ehist = []
            tech.update(earnings_feats(bl, bl.n - 1, ehist))
            tech.update(risk_feats(bl, bl.n - 1, bm))
            extras = dict(realtime=rt, peRange=None, peRangeErr=None, revRange=None, priceYoYRange=None,
                          sector=None, sectorBenchmark=None, tech=tech)
            extras['earnings'] = (earn_cal or {}).get(to_fmp_symbol(sid).upper()) or next_earnings_from_hist(ehist)
            if ex_flags.get('pe'):
                try:
                    extras['peRange'] = fetch_pe_range(sid, token)
                except Exception as ex2:  # noqa
                    extras['peRangeErr'] = str(ex2)
            if vx_live:
                tech['vix'] = vx_live[1][-1]
            if ex_flags.get('fq'):   # 財報品質＋P/E 位階（季報三張表，用已公布的最新四季）
                try:
                    _fh = fetch_fin_hist(sid, token, limit=16)
                    tech.update(fin_feats_series(bl, _fh, inclusive=True)[1](bl.n - 1))
                    try:   # 2026-11-22 上一季財報時的 F 分數（偵測「F 從≥6 掉到<6」）
                        _kh = sorted([h for h in _fh if h.get('av') and h['av'] <= _ds(dt.date.today())], key=lambda h: h['d'])
                        tech['fscorePrev'] = piotroski_f(_kh[:-1]) if len(_kh) > 8 else None
                    except Exception:  # noqa
                        tech['fscorePrev'] = None
                except Exception as ex2:  # noqa
                    extras['fqErr'] = str(ex2)[:150]
            if ex_flags.get('ev'):   # 評等升降／內部人買進／流通股數（各 1 次 API，內部人可能 1～2 次）
                td_ = _ds(dt.date.today())
                for fn_ in (lambda: shares_feats(td_, fetch_shares_hist(sid, token, limit=8), True),
                            lambda: grade_feats(td_, fetch_grades_hist(sid, token), True),
                            lambda: insider_feats(td_, fetch_insider_hist(sid, token, _ds(dt.date.today() - dt.timedelta(days=100))), True)):
                    try:
                        tech.update(fn_())
                    except Exception as ex3:  # noqa
                        extras['evErr'] = str(ex3)[:150]
            if ex_flags.get('pt'):   # 分析師目標價：逐筆目標價算上檔空間／近30日調整；抓不到改用共識目標價
                try:
                    pth = fetch_pt_hist(sid, token, _ds(dt.date.today() - dt.timedelta(days=400)))
                    pf = pt_feats(bl, bl.n - 1, pth, inclusive=True)
                    tech.update(pf)
                    extras['ptInfo'] = dict(pf, src='逐筆', n=len(pth))
                except Exception as ex2:  # noqa
                    try:
                        c = fetch_pt_consensus(sid, token)
                        tc = float(c.get('targetConsensus')) if c and c.get('targetConsensus') else None
                        up = (tc / bl.close[-1] - 1) * 100 if tc and bl.close[-1] else None
                        tech['ptUpside'] = up
                        extras['ptInfo'] = dict(ptUpside=up, ptFirms90=None, ptRevNet30=None, src='共識', target=tc)
                    except Exception as ex3:  # noqa
                        extras['ptErr'] = f'{ex2}／{ex3}'
            if ex_flags.get('rev'):
                try:
                    extras['revRange'] = fetch_revenue_yoy_qoq(sid, token)
                except Exception:  # noqa
                    pass
            if ex_flags.get('pxyoy'):
                try:
                    qs = [dict(year=q['year'], quarter=q['quarter']) for q in extras['revRange']] if extras['revRange'] else None
                    extras['priceYoYRange'] = fetch_quarterly_avg_price_yoy(sid, token, qs)
                except Exception:  # noqa
                    pass
            if ex_flags.get('sector'):
                try:
                    extras['sector'] = fetch_profile(sid, token).get('sector')
                    extras['sectorBenchmark'] = get_sector_benchmark(token, max(days, LONG_HISTORY_DAYS), extras['sector'])   # 類股動能要約7個月
                except Exception:  # noqa
                    pass
            r = analyze_stock(sid, fetch_name(sid, token, names), rows, bm, vpp, extras)
            try:
                r['industry'] = get_industry(sid, token)
            except Exception:  # noqa
                r['industry'] = ''
            results.append(r)
            log(f"✅ {sid} {r['name']}  得分:{r['total']}" + ('　🔴即時' if rt else ''))
        except Exception as ex:  # noqa
            log(f'❌ {sid} 失敗：{ex}')
        if progress:
            progress(i + 1, len(stocks))
        if i < len(stocks) - 1 and delay:
            time.sleep(delay)
    ind_save()
    results.sort(key=lambda r: -r['total'])
    if mkt:
        attach_mkt(results, token, bm, vx_live)
    ensure_flagsets(results)
    return results


def attach_mkt(results, token, bm, vx_live):
    """大盤資料（K線位置、評分卡即時讀數、VIX）掛到每檔結果上；全市場分批時只在最後做一次"""
    _bmc = list(bm.close) if bm is not None and getattr(bm, 'close', None) else None
    _bmd = list(bm.date) if _bmc else None
    _sc = mp_load()
    _mpr = mp_live(token, _sc) if _sc and _sc.get('w') else None
    for r in results:
        r['mkt_pred'] = _mpr
        r['bm_close'] = _bmc
        r['bm_date'] = _bmd   # 2026-11-06 📍 組合報酬監控算同期 SPY 報酬用
        r['vix'] = vx_live   # 大盤K線位置用（同一份清單，不重複佔記憶體）


def pick_candidate(r, K):
    """本月建議組合的候選股（跟 summary_frame 的 _sw & ~_warn 同一套）：命中 S 或 W，排除毛利率年減≥2pp／近20日平淡／中期弱勢"""
    rw = r.get('row') or {}
    if not (matched_combos(rw, K['STOCK_PICK_COMBOS']) or matched_combos(rw, K.get('BT_WIN_COMBOS', []))):
        return False
    return not ((isnum(rw.get('gmYoY')) and rw['gmYoY'] <= -2) or (isnum(rw.get('max1d20')) and rw['max1d20'] < 3)
                or (isnum(rw.get('rs12_1')) and rw['rs12_1'] <= -20))


LITE_KEYS = ('px', 'ind', 'p60', 'rocket')   # 2026-12-05 全市場分批：非候選股多留這幾個欄位，因子選股才能在全市場排名


def lite_extra(r):
    """全市場分批時，非候選股丟掉K線前先留：收盤價、產業、近60日漲幅、🚀修正期強勢"""
    out = dict(px=None, ind=r.get('industry') or r.get('sector') or '', p60=None, rocket=False)
    try:
        c = r['bars'].close
        out['px'] = float(c[-1])
        out['p60'] = (c[-1] / c[-61] - 1) * 100 if len(c) > 61 and c[-61] > 0 else None
        out['rocket'] = bool(rocket_flag(r.get('row') or {}, r['bars']))
    except Exception:  # noqa
        pass
    return out


def lite_factor_frame(pool, K):
    """2026-12-05 全市場分批跑完後，用「全部股票」（候選＋摘要列）組因子選股要的欄位；
    以前因子選股只在本月建議候選股（命中 S／W）裡排名，等於沒有全市場排名"""
    vx = next((p['row'].get('vix') for p in pool if isnum((p.get('row') or {}).get('vix'))), None)
    pool = [p for p in pool if isnum((p.get('row') or {}).get('rs6_1'))]
    try:   # 2026-12-06 一次算全部條件（逐檔算太慢），供追高組合／飆股率用
        _fl = build_condition_flags(pd.DataFrame([p['row'] for p in pool]))
        _fl = {k: np.asarray(pd.Series(v).fillna(False).astype(bool)) for k, v in _fl.items()}
        _fsets = [frozenset(k for k, v in _fl.items() if v[j]) for j in range(len(pool))]
    except Exception:  # noqa
        _fsets = [None] * len(pool)
    _hot = K.get('BT_HOT_COMBOS', []) if isinstance(K, dict) else []
    recs = []
    for p, _fs_ in zip(pool, _fsets):
        rw = dict(p.get('row') or {})
        if _fs_ is not None:
            rw['_flagset'] = _fs_
        if p.get('bars') is not None:
            ex = lite_extra(p)
        else:
            ex = {k: p.get(k) for k in LITE_KEYS}
        g = lambda f: rw.get(f) if isnum(rw.get(f)) else None
        sec = ex.get('ind') or p.get('industry') or (_ind_load().get(p['stockId']) or ['', ''])[0] or ''
        recs.append({'類股': sec, '股票': p['stockId'], '名稱': (p.get('name') or '') + top30_tags(rw), '股價': ex.get('px'),
                     '_rs6': g('rs6_1'), '_rs12': g('rs12_1'), '_accr': g('accr'), '_drop5': g('drop5'), '_bbpos': g('bbPos'), '_hi52': g('high52Dist'), '_max1d': g('max1d20'), '_rs20': g('relStrength20'), '_fcfy': g('fcfYld'), '_gap3': g('gapUp3'),
                     '🎯回檔飆股': (lambda _a, _b: '🎯🎯' if bool(_b.iloc[0]) else ('🎯' if bool(_a.iloc[0]) else ''))(*pullback_moon_raw(lambda f: pd.Series([rw.get(f) if isnum(rw.get(f)) else (vx if f == 'vix' else np.nan)], dtype=float))),
                     '_vol': g('ivol60'), '_beta': g('beta60'), '_vix': g('vix') if g('vix') is not None else vx,
                     '_fs': g('fscore'), '_fsp': g('fscorePrev'), '_chase': bool(matched_combos(rw, FACTOR_CHASE_COMBOS)),
                     '_sec': sec, '_p60': ex.get('p60'), '_cmf': g('cmf20'), '_pdi': g('plusDI'), '_v3': g('vol3Ratio'),
                     '_rocket': bool(ex.get('rocket'))})
        try:
            _mf = matched_combos(rw, _hot)
            recs[-1]['最高飆股率%'], recs[-1]['_moonBy'] = _best_stat([('F', _hot, _mf)], 'moon', K, None)
            recs[-1]['飆股率筆數'] = moon_n(recs[-1]['_moonBy'], K, None)
            recs[-1]['_moonN'] = len(_mf)
        except Exception:  # noqa
            pass
    return pd.DataFrame(recs)


# 2026-12-05 全市場分批自動跑：自動勾選選股規則用到的資料（按鈕 on_click 先改勾選框，畫面上也會打勾）
#   fq＝💎財報品質（應計比率／F分數／毛利率年增：因子選股、S8、營運雙優、⚠️毛利率年減）
#   sector＝🏭類股（S7「所屬類股近6個月弱於大盤」）；rev＋pxyoy＝📈營收／💹均價YoY（#／M 組合的乖離度、均價YoY）
#   不自動勾：🎯目標價（只有1個飆股組合用到，三年驗證無效、每檔多1～3次API）、🧾評等／內部人（沒有組合用到）、📐P/E區間（只顯示）
FM_REQUIRED_FLAGS = ('fq', 'sector', 'rev', 'pxyoy')


def fm_flags_on():
    import streamlit as _st   # streamlit 只在 main() 裡 import 成 st，這裡要自己 import
    for k in FM_REQUIRED_FLAGS:
        _st.session_state['x_' + k] = True


FULL_CHUNK = 200   # 2026-11-12 全市場分批：每批幾檔（降低記憶體）


FM_CKPT_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fm_ckpt_us.json.gz')   # 2026-11-12 伺服器端自動存進度（session 斷線但 App 沒重開時可還原）


def fm_ckpt_save(data, done_n, cand_n):
    try:
        with open(FM_CKPT_FILE, 'wb') as fh:
            fh.write(data)
        with open(FM_CKPT_FILE + '.meta', 'w', encoding='utf-8') as fh:
            json.dump(dict(time=dt.datetime.now().strftime('%m/%d %H:%M'), done=done_n, cand=cand_n), fh)
    except Exception:  # noqa
        pass


def fm_ckpt_meta():
    try:
        with open(FM_CKPT_FILE + '.meta', 'r', encoding='utf-8') as fh:
            return json.load(fh)
    except Exception:  # noqa
        return None


def _univ_tag():
    """2026-11-12 進度／結果檔名標示股票池（上傳多檔時分得清楚）"""
    import streamlit as _st
    t = str(_st.session_state.get('fm_univ') or '')
    return re.sub(r'[^0-9A-Za-z\u4e00-\u9fff＋+]', '', t.replace('清單', '').replace('（約2000檔）', '')) or '全市場'


def fm_ckpt_merge(ds):
    """2026-11-12 多個進度／結果檔合併（例如上市、上櫃各跑一次）：股票池、已分析、候選股取聯集，摘要列合併 → 按開始只重跑候選股，選出合併後的前20檔"""
    ds = [d for d in ds if d]
    if not ds:
        return None
    if len(ds) == 1:
        return ds[0]
    out = dict(v=1, date=max(str(d.get('date') or '') for d in ds), stocks=[], done=[], cand_ids=[], pool=[], diag={})
    seen = {k: set() for k in ('stocks', 'done', 'cand_ids')}
    pool_ids = set()
    for d in ds:
        for k in ('stocks', 'done', 'cand_ids'):
            for x in d.get(k) or []:
                if str(x) not in seen[k]:
                    seen[k].add(str(x))
                    out[k].append(str(x))
        for p in d.get('pool') or []:
            if str(p.get('stockId')) not in pool_ids:
                pool_ids.add(str(p.get('stockId')))
                out['pool'].append(p)
        for k, v in (d.get('diag') or {}).items():
            if k != 'n' and isinstance(v, (int, float)):
                out['diag'][k] = out['diag'].get(k, 0) + v
    return out


def fm_ckpt_bytes(state):
    """2026-11-12 全市場分批進度檔（.json.gz）：已分析清單、候選股代號、其他股票的摘要列。App 重開（記憶體超限）後上傳就能接著跑；
    候選股只存代號，接續時重新分析（數量少），其他股票直接用存下的摘要"""
    import gzip
    st_ = dict(state)
    st_['pool'] = [dict(stockId=p['stockId'], name=p.get('name'), total=p.get('total'),
                        row={k: v for k, v in (p.get('row') or {}).items() if not k.startswith('_')},
                        **{k: p.get(k) for k in LITE_KEYS if k in p}) for p in state.get('pool') or []]
    return gzip.compress(json.dumps(st_, ensure_ascii=False, default=_json_default).encode('utf-8'))


def fm_ckpt_load(f):
    import gzip
    raw = f.read() if hasattr(f, 'read') else f
    try:
        raw = gzip.decompress(raw)
    except Exception:  # noqa
        pass
    d = json.loads(raw.decode('utf-8'))
    for p in d.get('pool') or []:
        p['lite'] = True
        p['row'] = p.get('row') or {}
    return d


def full_market_analyze(stocks, token, days, use_rt, ex_flags, vpp, delay, K, chunk=FULL_CHUNK, log=None, progress=None, names=None, resume=None, on_batch=None):
    """2026-11-06 全市場分批自動跑：每批算完只留「本月建議候選股」的完整結果，其他股票只留一列摘要（給大盤溫度計算廣度），
    K線等大資料直接丟掉 → 記憶體只跟候選股數量有關。每檔的多方力道／命中只看自己的資料，結果跟一次跑完全市場相同"""
    log = log or (lambda m: None)
    # 2026-11-12 從進度檔接續：已分析的非候選股直接用存下的摘要，候選股（只存代號）重新分析
    resume = resume or {}
    _rc = set(str(x) for x in resume.get('cand_ids') or [])
    _done0 = [str(x) for x in resume.get('done') or []]
    pool0 = [p for p in resume.get('pool') or [] if str(p.get('stockId')) not in _rc]
    _skip = set(_done0) - _rc
    todo = [x for x in stocks if str(x) not in _skip]
    done = [x for x in _done0 if x not in _rc]
    full_stocks = stocks
    stocks = todo
    cands, pool, nb = [], list(pool0), (len(stocks) + chunk - 1) // chunk
    _held = set(str(x) for x in ((load_pick_meta() or {}).get('ids') or []))
    for k in range(nb):
        part = stocks[k * chunk:(k + 1) * chunk]
        res = batch_analyze(part, token, days, use_rt, ex_flags, vpp, delay, log,
                            (lambda i, n, k=k: progress(k * chunk + i, len(stocks))) if progress else None, names=names, mkt=False)
        ensure_flagsets(res)
        for r in res:
            if pick_candidate(r, K) or r['stockId'] in _held:   # 2026-11-08 持股也留完整結果（報酬監控＋換股檢查要用）
                cands.append(r)
            else:
                pool.append(dict(stockId=r['stockId'], name=r['name'], total=r['total'], row=r['row'], lite=True, **lite_extra(r)))   # 2026-12-05 因子選股／預估區間用
        done.extend(str(x) for x in part)
        if on_batch:
            try:
                on_batch(dict(v=1, date=str(dt.date.today()), stocks=[str(x) for x in full_stocks], done=list(done),
                              cand_ids=[str(r['stockId']) for r in cands], pool=pool,
                              diag=dict(locals().get('diag') or {})), k + 1, nb)
            except Exception:  # noqa
                pass
        del res
        gc.collect()
        log(f'🌐 第 {k + 1}/{nb} 批完成：已分析 {len(cands) + len(pool)} 檔，本月建議候選累計 {len(cands)} 檔')
    cands.sort(key=lambda r: -r['total'])
    try:
        bm = fetch_benchmark(token, max(days, LONG_HISTORY_DAYS))
    except Exception:  # noqa
        bm = None
    attach_mkt(cands, token, bm, fetch_vix(token, 400))
    return cands, pool


# ════════════════════════════════════════════════════════════════════
#  命中組合：匯出與每日追蹤
#  追蹤紀錄存在程式同資料夾的 combo_hits_log_us.csv（每次批次分析自動累加，
#  同一天同一檔只記一次），之後用「更新追蹤報酬」抓最新股價，計算命中後的
#  實際表現，並依組合彙總「實盤」勝率，跟回測記錄的勝率對照。
# ════════════════════════════════════════════════════════════════════
HIT_LOG_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'combo_hits_log_us.csv')
HIT_COLS = ['日期', '股票代號', '股票名', '股價', '漲跌%', '命中組合', '勝率', '飆股比例', 't值', '命中編號', '盤中']


def is_intraday_hit(rec):
    """盤中（即時資料）加入追蹤的命中：2026-10-19 前盤中成交量沒換算成全天量，容易誤判『地量』；
    舊紀錄沒有『盤中』欄位，就把含『地量』條件的命中視為疑似盤中假訊號"""
    v = rec.get('盤中')
    if isinstance(v, str) and v:
        return v == '是'
    if v is None or (isinstance(v, float) and v != v):
        return '地量' in str(rec.get('命中組合') or '')
    return False


# ── 每個組合的勝率／飆股比例／t值(同日調整) ──
# 優先用「這次程式裡跑過的回測」即時計算；沒跑回測時，退回 2026-09-27 美股回測檔案的記錄值
# （COMBO_REF_STATS，只有當時進榜的組合才有），再退回各組合原本的歷史記錄。
def combo_norm_key(combo):
    return ' ＋ '.join(sorted(combo))


def compute_live_combo_stats(df, combos, moon_threshold=30.0, moon_df=None):
    """用回測原始紀錄算每個組合 5/10/20日 的勝率、t值(同日調整)、飆股比例，回傳 {正規化key: stats}"""
    out = {}
    if df is None or not len(df):
        return out
    flags = build_condition_flags(df)
    uniq = {combo_norm_key(c): c for c in combos}
    for h in HORIZONS:
        col = f'ret{h}d'
        if col not in df.columns:
            continue
        valid = df[col].notna().values
        ret = df[col].values.astype(float)
        ret_raw = moon_df[col].values.astype(float) if moon_df is not None else ret
        dm = df.groupby('evalDate')[col].transform('mean').values.astype(float) if 'evalDate' in df.columns else np.nanmean(ret)
        exr = ret - dm
        for k, c in uniq.items():
            if any(x not in flags for x in c):
                continue
            m = valid & np.logical_and.reduce([flags[x].values for x in c])
            n = int(m.sum())
            if n < 5:
                continue
            r, ex, rr = ret[m], exr[m], ret_raw[m]
            sd = ex.std(ddof=1) if n > 1 else 0
            d = out.setdefault(k, {'win': {}, 't': {}, 'moon': {}, 'n': {}, 'src': '本次回測'})
            d['n'][str(h)] = n
            d['win'][str(h)] = round((r > 0).mean() * 100, 1)
            d['t'][str(h)] = round(ex.mean() / (sd / math.sqrt(n)), 2) if sd > 0 else None
            d['moon'][str(h)] = round((rr > moon_threshold).mean() * 100, 1)
    return out


# 2026-12-09 即時統計（載入的回測）要至少 30 筆才採用；不足就用內建記錄值
#   回測（2017～2026，用上一段半年回測的即時飆股率標記下一段）：顯示飆股率 >33% 的 119 筆，之後 20 日平均 −0.5%、超額 −2.6%、
#   真的漲 >30% 只有 2.5%（飆股率 0～33% 的是 +2.0%／+0.65／7.1%）→ 小樣本高飆股率是假象
LIVE_MIN_N = 30


def combo_stats(combo, kind, K, live=None):
    """kind: 'S' / '#' / 'M'；回傳 {'win':{h:v}, 't':{h:v}, 'moon':{h:v}, 'n':{h:筆數}, 'src':...}"""
    st_ = _combo_stats_ref(combo, kind, K)
    k = combo_norm_key(combo)
    L = (live or {}).get(k)
    if L:
        used = 0
        for h, n in (L.get('n') or {}).items():
            if n is not None and n >= LIVE_MIN_N:
                for key in ('win', 't', 'moon'):
                    if (L.get(key) or {}).get(h) is not None:
                        st_.setdefault(key, {})[h] = L[key][h]
                st_.setdefault('n', {})[h] = n
                used += 1
        if used:
            st_['src'] = '本次回測' if not st_.get('src') else f"本次回測＋{st_['src']}"
    return st_


def _combo_stats_ref(combo, kind, K):
    k = combo_norm_key(combo)
    ref = K.get('COMBO_REF_STATS', {}).get(k, {})
    st_ = {'win': dict(ref.get('win', {})), 't': dict(ref.get('t', {})), 'moon': dict(ref.get('moon', {})),
           'src': '回測記錄值' if ref else ''}
    key = ' ＋ '.join(combo)
    if kind == 'S':
        for h, e in (K['STOCK_PICK_STATS'].get(key) or {}).items():
            st_['win'].setdefault(h, e['win'])
            st_['t'].setdefault(h, e['t'])
        st_['src'] = st_['src'] or '選股型記錄'
    elif kind == '#' and not st_['win']:
        for h, v in (K['PINNED_COMBO_WINRATES'].get(key) or {}).items():
            st_['win'][h] = v
        st_['src'] = st_['src'] or '舊版記錄'
    elif kind == 'M' and not st_['moon']:
        for h, e in (K['MOONSHOT_COMBO_STATS'].get(key) or {}).items():
            st_['moon'][h] = e['pct']
        st_['src'] = st_['src'] or '舊版記錄'
    elif kind == 'W':
        for h, e in (K.get('BT_WIN_STATS', {}).get(key) or {}).items():
            st_['win'].setdefault(h, e['win'])
            st_['t'].setdefault(h, e['t'])
        st_['src'] = st_['src'] or '三年回測'
    elif kind == 'F':
        for h, e in (K.get('BT_HOT_STATS', {}).get(key) or {}).items():
            st_['moon'].setdefault(h, e['pct'])
            if e.get('n'):
                st_.setdefault('n', {})[h] = e['n']
        st_['src'] = st_['src'] or '三年回測'
    return st_


def fmt_hz(d, pct=True):
    if not d:
        return '—'
    parts = [f"{h}日{v}{'%' if pct else ''}" for h, v in sorted(d.items(), key=lambda kv: int(kv[0])) if v is not None]
    return '/'.join(parts) if parts else '—'


def best_t(st_):
    vals = [v for v in (st_.get('t') or {}).values() if v is not None]
    return max(vals) if vals else None


def hit_records(results, K, live=None):
    """批次分析結果中有命中指定組合的股票（欄位：日期/代號/名稱/股價/漲跌%/命中組合/勝率/飆股比例/t值）
    「勝率／飆股比例／t值」每一行對應「命中組合」的同一行。"""
    ensure_flagsets(results)
    out = []
    for r in results:
        mp = matched_combos(r['row'], K['PINNED_COMBOS'])
        mm = matched_combos(r['row'], K['MOONSHOT_COMBOS'])
        ms = matched_combos(r['row'], K['STOCK_PICK_COMBOS'])
        mw = matched_combos(r['row'], K.get('BT_WIN_COMBOS', []))
        mf = matched_combos(r['row'], K.get('BT_HOT_COMBOS', []))
        if not mp and not mm and not ms and not mw and not mf:
            continue
        b = r['bars']
        e = b.n - 1
        if not b.close[e] or b.close[e] <= 0:   # 0價（無成交／暫停交易）不列入命中
            continue
        pc = b.close[e - 1] if e >= 1 else b.close[e]
        lines, codes, wins, moons, ts = [], [], [], [], []

        def add(code, tag, c, kind):
            st_ = combo_stats(c, kind, K, live)
            bt = best_t(st_)
            lines.append(f"{code}{tag} " + '＋'.join(c) + (f'（t={bt}）' if bt is not None else ''))
            codes.append(code)
            wins.append(fmt_hz(st_['win']))
            moons.append(fmt_hz(st_['moon']))
            ts.append(fmt_hz(st_['t'], pct=False))
        for i in ms:
            add(f'S{i + 1}', '[選股型]', K['STOCK_PICK_COMBOS'][i], 'S')
        for i in mp:
            c = K['PINNED_COMBOS'][i]
            add(f'#{i + 1}', '[高勝率·擇時型]' if is_timing_combo(c) else '[高勝率]', c, '#')
        for i in mm:
            add(f'M{i + 1}', '[高標股]', K['MOONSHOT_COMBOS'][i], 'M')
        # 回測自動入選：每類只取最強的5組（避免一檔命中幾十組時紀錄過長）
        for i in sorted(mw, key=lambda i: -(best_t(combo_stats(K['BT_WIN_COMBOS'][i], 'W', K, live)) or 0))[:5]:
            c = K['BT_WIN_COMBOS'][i]
            add(f'W{i + 1}', '[回測高勝率·擇時型]' if is_timing_combo(c) else '[回測高勝率]', c, 'W')
        for i in sorted(mf, key=lambda i: -max(list(combo_stats(K['BT_HOT_COMBOS'][i], 'F', K, live)['moon'].values()) or [0]))[:5]:
            add(f'F{i + 1}', '[回測飆股]', K['BT_HOT_COMBOS'][i], 'F')
        out.append({'日期': b.date[e], '股票代號': r['stockId'], '股票名': r['name'], '股價': round(b.close[e], 2),
                    '漲跌%': round((b.close[e] - pc) / pc * 100, 2) if pc else None,
                    '命中組合': '\n'.join(lines), '勝率': '\n'.join(wins), '飆股比例': '\n'.join(moons),
                    't值': '\n'.join(ts), '命中編號': ' '.join(codes), '盤中': '是' if r.get('realtime') else ''})
    return out


def hits_excel_bytes(recs, sheet='命中組合股票'):
    df = pd.DataFrame(recs, columns=HIT_COLS)
    return sheets_to_xlsx([(sheet, df)], widths=[12, 10, 12, 10, 9, 80, 26, 26, 26, 22, 6], wrap=True)


def load_hit_log():
    try:
        df = pd.read_csv(HIT_LOG_FILE, dtype={'股票代號': str, '日期': str})
        # 股價≤0 的紀錄是資料源當天回傳0價（無成交／暫停交易）造成的假命中，直接排除
        px_ = pd.to_numeric(df['股價'], errors='coerce')
        return df[~(px_ <= 0)].reset_index(drop=True)
    except Exception:  # noqa
        return pd.DataFrame(columns=HIT_COLS)


def append_hit_log(recs):
    """把命中紀錄累加到追蹤檔（同一天同一檔只保留一筆，以最新的為準），回傳新增筆數"""
    if not recs:
        return 0
    old = load_hit_log()
    new = pd.DataFrame(recs, columns=HIT_COLS)
    before = set(zip(old['日期'], old['股票代號'])) if len(old) else set()
    df = pd.concat([old, new], ignore_index=True).drop_duplicates(['日期', '股票代號'], keep='last')
    df = df.sort_values(['日期', '股票代號']).reset_index(drop=True)
    df.to_csv(HIT_LOG_FILE, index=False, encoding='utf-8-sig')
    return sum(1 for r in recs if (r['日期'], r['股票代號']) not in before)


def track_performance(log_df, token, delay=0.3, progress=None):
    """抓每檔追蹤股票從命中日到今天的股價，算命中後的表現"""
    if not len(log_df):
        return pd.DataFrame()
    first = min(log_df['日期'])
    days = (dt.date.today() - dt.date.fromisoformat(first)).days + 10
    sids = sorted(set(log_df['股票代號']))
    px = {}
    for i, sid in enumerate(sids):
        try:
            px[sid] = fetch_price(sid, token, days)
        except Exception:  # noqa
            px[sid] = []
        if progress:
            progress(i + 1, len(sids))
        if delay and i < len(sids) - 1:
            time.sleep(delay)
    out = []
    for r in log_df.to_dict('records'):
        rows = px.get(r['股票代號']) or []
        dates = [x['date'] for x in rows]
        rec = {k: r.get(k) for k in ('日期', '股票代號', '股票名', '股價', '命中編號', '命中組合', '盤中')}
        import bisect
        k = bisect.bisect_right(dates, str(r['日期'])) - 1   # 命中日（或之前最近的交易日）
        if k < 0:
            rec.update({'持有天數': None, '最新價': None, '目前報酬%': None})
            out.append(rec)
            continue
        ent = rows[k]['close']
        after = rows[k + 1:]
        rec['持有天數'] = len(after)
        rec['最新價'] = rows[-1]['close']
        rec['目前報酬%'] = round((rows[-1]['close'] - ent) / ent * 100, 2)
        for h in (5, 10, 20):
            rec[f'{h}日報酬%'] = round((after[h - 1]['close'] - ent) / ent * 100, 2) if len(after) >= h else None
        rec['最大漲幅%'] = round((max(x['high'] for x in after) - ent) / ent * 100, 2) if after else None
        rec['最大回檔%'] = round((min(x['low'] for x in after) - ent) / ent * 100, 2) if after else None
        out.append(rec)
    return pd.DataFrame(out)


def combo_track_summary(perf, K):
    """依組合彙總命中後的實際表現，並附上回測記錄值對照"""
    if perf is None or not len(perf):
        return pd.DataFrame()
    rows = []
    ex = perf.assign(編號=perf['命中編號'].fillna('').str.split()).explode('編號')
    ex = ex[ex['編號'].astype(str).str.len() > 0].copy()

    def cur_combo(code):
        idx = int(code[1:]) - 1
        lst = (K['STOCK_PICK_COMBOS'] if code.startswith('S') else K['PINNED_COMBOS'] if code.startswith('#')
               else K.get('BT_WIN_COMBOS', []) if code.startswith('W') else K.get('BT_HOT_COMBOS', []) if code.startswith('F')
               else K['MOONSHOT_COMBOS'])
        return lst[idx] if 0 <= idx < len(lst) else None

    def logged_combo(code, txt):
        """從追蹤紀錄當時寫下的「命中組合」文字取出這個編號的組合（清單改版後舊紀錄仍對得上）"""
        for line in str(txt or '').split('\n'):
            m = re.match(r'^' + re.escape(code) + r'\[[^\]]*\]\s*(.+?)(（t=.*）)?$', line.strip())
            if m:
                return m.group(1).strip()
        return None
    ex['_combo'] = [logged_combo(c, t) or ('＋'.join(cur_combo(c)) if cur_combo(c) else '') for c, t in
                    zip(ex['編號'], ex['命中組合'] if '命中組合' in ex.columns else [None] * len(ex))]
    for (code, ctext), g in ex.groupby(['編號', '_combo']):
        combo = cur_combo(code)
        if combo is None or '＋'.join(combo) != ctext:   # 清單已改版：顯示當時的組合，不套用現在的回測記錄
            row_code, combo_txt, rec_txt = code + '(舊版)', ctext, '（舊版清單組合）'
        else:
            row_code, combo_txt = code, ctext
            if code.startswith('S'):
                rec_txt = format_stockpick_stats(K['STOCK_PICK_STATS'].get(' ＋ '.join(combo)))
            elif code.startswith('#'):
                rec_txt = ('[擇時型] ' if is_timing_combo(combo) else '') + format_winrates(K['PINNED_COMBO_WINRATES'].get(' ＋ '.join(combo)))
            elif code.startswith('W'):
                rec_txt = '　'.join(f"{h}日 勝率{e['win']}% t={e['t']}" for h, e in sorted(K['BT_WIN_STATS'].get(' ＋ '.join(combo), {}).items(), key=lambda kv: int(kv[0])))
            elif code.startswith('F'):
                rec_txt = format_moonshot_stats(K['BT_HOT_STATS'].get(' ＋ '.join(combo)))
            else:
                rec_txt = format_moonshot_stats(K['MOONSHOT_COMBO_STATS'].get(' ＋ '.join(combo)))
        row = {'編號': row_code, '條件組合': combo_txt, '命中次數': len(g),
               '目前平均報酬%': round(g['目前報酬%'].mean(), 2) if g['目前報酬%'].notna().any() else None}
        for h in (5, 10, 20):
            v = g[f'{h}日報酬%'].dropna() if f'{h}日報酬%' in g else pd.Series(dtype=float)
            row[f'{h}日已滿筆數'] = len(v)
            row[f'{h}日平均%'] = round(v.mean(), 2) if len(v) else None
            row[f'{h}日勝率%'] = round((v > 0).mean() * 100, 1) if len(v) else None
        row['回測記錄'] = rec_txt
        rows.append(row)
    df = pd.DataFrame(rows)
    return df.sort_values(['命中次數'], ascending=False).reset_index(drop=True)


# ── 每日排程（命令列模式）──
DAILY_USAGE = """每日追蹤（命令列）：
  python stock_analyzer_us_poc.py daily [--list sp500|nasdaq100|sox|all2000|all2000a|all2000b|top100|我的清單] \\
                                        [--token XXX] [--days 180] [--no-extras] [--out 資料夾]
  token 也可用環境變數 FMP_API_KEY。流程：抓清單 → 批次分析 → 命中組合累加到 combo_hits_log_us.csv
  → 更新所有追蹤股票的報酬 → 輸出「美股命中組合_日期.xlsx」（今日命中／追蹤明細／組合彙總）。
  top100＝全市場約2000檔逐檔查報價後取漲幅前100＋成交量前100（限流280次/分，約需7～10分鐘）。
  建議排程在美股收盤後（台灣時間早上 6:00 之後）執行。"""


def run_daily(argv):
    import argparse
    ap = argparse.ArgumentParser(description=DAILY_USAGE, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--list', default='sp500')
    ap.add_argument('--token', default=os.environ.get('FMP_API_KEY', ''))
    ap.add_argument('--days', type=int, default=180)
    ap.add_argument('--no-extras', action='store_true')
    ap.add_argument('--delay', type=float, default=0.0)
    ap.add_argument('--rate', type=int, default=280, help='每分鐘API上限')
    ap.add_argument('--out', default=os.path.dirname(os.path.abspath(__file__)))
    a = ap.parse_args(argv)
    if not a.token:
        print('❌ 請用 --token 或環境變數 FMP_API_KEY 提供 FMP API Key')
        return 1
    set_rate_limit(a.rate)
    K = CONSTANTS()
    if a.list == 'top100':
        res, n_uni = fetch_market_snapshot(a.token, progress=lambda i, n: print(f'  報價掃描 {i}/{n}', end='\r'))
        gain = [r['id'] for r in sorted([r for r in res if r['pct'] is not None], key=lambda r: -r['pct'])[:100]]
        vol = [r['id'] for r in sorted([r for r in res if r['volume'] is not None], key=lambda r: -r['volume'])[:100]]
        stocks = list(dict.fromkeys(gain + vol))
        print(f'\n✅ 掃描 {n_uni} 檔，漲幅前100＋成交量前100，合併去重 {len(stocks)} 檔')
    else:
        src = {'sp500': K['SP500_LIST'], 'nasdaq100': K['NASDAQ100_LIST'], 'sox': K['SOX_LIST']}.get(a.list)
        if a.list in ('all2000', 'all2000a', 'all2000b'):
            uni = fetch_market_universe(a.token)
            src = [u['id'] for u in uni]
            if a.list != 'all2000':
                src = all2000_part(src, 0 if a.list == 'all2000a' else 1)
            K['SP500_NAMES'] = {**K['SP500_NAMES'], **{u['id']: u['name'] for u in uni}}
            print(f'✅ 全美股清單 {len(src)} 檔（股價≥10、成交金額≥1000萬美元）')
        if src is None:
            src = load_custom_lists(K).get(a.list, [])
        stocks = list(src)
    ex = dict(pe=False, rev=not a.no_extras, pxyoy=not a.no_extras, sector=not a.no_extras)
    results = batch_analyze(stocks, a.token, a.days, False, ex, VP_DEFAULTS, a.delay, log=print, names=K['SP500_NAMES'])
    _reg = batch_market_regime(results)
    if _reg:
        print(regime_banner(_reg).replace('**', ''))
    _ml, _mt, _kp = market_panel_lines(results, K)
    for _ln in _ml + ['📋 大盤指引'] + market_guide_lines(_mt, _kp, next((r.get('mkt_pred') for r in results if r.get('mkt_pred')), None)):
        print(_ln.replace('**', ''))
    recs = hit_records(results, K)
    added = append_hit_log(recs)
    print(f'📌 今日命中 {len(recs)} 檔，新增 {added} 筆追蹤紀錄 → {HIT_LOG_FILE}')
    perf = track_performance(load_hit_log(), a.token, delay=0.0)
    summ = combo_track_summary(perf, K)
    fn = os.path.join(a.out, f'美股命中組合_{dt.date.today()}.xlsx')
    with open(fn, 'wb') as f_:
        f_.write(sheets_to_xlsx([('今日命中', pd.DataFrame(recs, columns=HIT_COLS)), ('追蹤明細', perf), ('組合彙總', summ)]))
    print(f'📥 已輸出 {fn}')
    return 0


# ════════════════════════════════════════════════════════════════════
#  Streamlit 介面
# ════════════════════════════════════════════════════════════════════
LISTS_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'stock_lists_us.json')


# 自訂清單：我的清單＋三種組合型態清單（可從批次分析摘要一鍵加入）＋我的清單4
STYLE_LISTS = [('進攻', '進攻組合型態'), ('穩健', '穩健組合型態'), ('彩券', '彩券組合型態')]
CUSTOM_SLOTS = ['我的清單'] + [n for _, n in STYLE_LISTS] + ['我的清單4', '因子選股20']   # 2026-11-20 每月因子選股
LIST_RENAME = {'我的清單1': '進攻組合型態', '我的清單2': '穩健組合型態', '我的清單3': '彩券組合型態'}


def add_to_custom_list(lists, name, ids):
    """把 ids 加進清單（保留原有、去重）→ 回傳新增檔數"""
    cur = list(lists.get(name, []))
    new = [x for x in dict.fromkeys(str(i) for i in ids) if x not in cur]
    lists[name] = cur + new
    return len(new)


def load_custom_lists(K):
    try:
        with open(LISTS_FILE, 'r', encoding='utf-8') as f:
            d = json.load(f)
    except Exception:  # noqa
        d = {}
    for o, n in LIST_RENAME.items():   # 舊版「我的清單1/2/3」→ 改名為三種組合型態清單（內容保留）
        if o in d:
            v = d.pop(o)
            if not d.get(n):
                d[n] = v
    d.setdefault('我的清單', K['MY_LIST_DEFAULT'])
    for k in CUSTOM_SLOTS[1:]:
        d.setdefault(k, [])
    return d

PICK_META_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pick_meta_us.json')


def load_pick_meta():
    try:
        with open(PICK_META_FILE, 'r', encoding='utf-8') as f:
            return json.load(f)
    except Exception:  # noqa
        return None


def save_pick_meta(m):
    try:
        with open(PICK_META_FILE, 'w', encoding='utf-8') as f:
            json.dump(m, f, ensure_ascii=False)
        return True
    except Exception:  # noqa
        return False


def pick_tracker(results, meta):
    """2026-11-06 本月建議組合報酬監控：存成「我的清單4」那天收盤當進場價，等權重算累計報酬、同期大盤（SPY）報酬、超額、個股漲跌。
    美股三年回測（V／Y 樣本）：本月建議每期（20日）平均約 +1.8%（等權大盤約 +1.4%）、每期勝率約 64%、贏大盤的期數約 53～56%"""
    if not meta or not meta.get('date') or not meta.get('ids'):
        return None
    d0 = meta['date']
    B = {r['stockId']: r for r in results if r.get('bars') is not None}
    ser, each = [], []
    for sid in meta['ids']:
        r = B.get(sid)
        if r is None:
            continue
        b = r['bars']
        i0 = bisect.bisect_right(b.date, d0) - 1   # 存檔當天（含）以前最後一根＝進場價
        if i0 < 0 or not b.close[i0]:
            continue
        ser.append(pd.Series([c / b.close[i0] for c in b.close[i0:]], index=b.date[i0:]))
        each.append((sid, r.get('name', sid), (b.close[-1] / b.close[i0] - 1) * 100))
    if not ser:
        return None
    nav = pd.concat(ser, axis=1).sort_index().ffill().mean(axis=1)
    out = dict(date=d0, n=len(ser), total=len(meta['ids']), days=len(nav) - 1, ret=(nav.iloc[-1] - 1) * 100,
               up=sum(1 for x in each if x[2] > 0), each=sorted(each, key=lambda x: -x[2]), mkt=None)
    r0 = next((r for r in results if r.get('bm_close') and r.get('bm_date')), None)
    if r0:
        bd, bc = r0['bm_date'], r0['bm_close']
        k0 = bisect.bisect_right(bd, d0) - 1
        if 0 <= k0 < len(bc) and bc[k0]:
            out['mkt'] = (bc[-1] / bc[k0] - 1) * 100
    return out


PICK_REF = (1.8, 1.9)   # 本月建議組合歷史每期（20日）平均報酬（美股 V／Y 樣本，扣成本）


def pick_tracker_text(t):
    if not t:
        return None
    col = lambda v: f":{'green' if v >= 0 else 'red'}[**{v:+.1f}%**]"   # 美股慣例：綠漲紅跌
    lo, hi = PICK_REF
    exp = f"{lo * t['days'] / 20:+.1f}～{hi * t['days'] / 20:+.1f}%" if 0 < t['days'] < 20 else f"{lo:+.1f}～{hi:+.1f}%"
    ex = t['ret'] - t['mkt'] if t.get('mkt') is not None else None
    if ex is None:
        judge = ''
    elif ex >= 0:
        judge = '　✅ 跑贏大盤'
    else:
        judge = '　⚠️ 落後大盤（單期落後很常見：歷史上約 45% 的期數輸大盤，不必提前出場，每10日照規則做換股檢查）'
    top = '、'.join(f"{sid} {v:+.1f}%" for sid, _, v in t['each'][:3])
    bot = '、'.join(f"{sid} {v:+.1f}%" for sid, _, v in t['each'][-3:][::-1])
    return (f"📍 組合報酬監控（{t['date']} 存成我的清單4，{t['n']}/{t['total']} 檔有資料）：持有第 {t['days']} 個交易日"
            + ('（已滿10日，該做換股檢查）' if t['days'] >= 10 else f"（第10日做換股檢查，還有 {10 - t['days']} 日）")
            + f"\n\n・組合累計 {col(t['ret'])}"
            + (f"｜同期大盤(SPY) {col(t['mkt'])}｜超額 {col(ex)}" if ex is not None else '')
            + f"｜上漲 {t['up']}/{t['n']} 檔｜歷史同期平均約 {exp}{judge}"
            + (f"\n\n・領先：{top}｜落後：{bot}" if t['n'] > 5 else '\n\n・個股：' + '、'.join(f"{sid} {v:+.1f}%" for sid, _, v in t['each'])))



def pick_rebalance(meta, elig, analyzed, n=None):
    """2026-11-08 兩週換股檢查：持股還在本月建議清單（不必前20）→續抱；分析過但已不在清單→賣；這次沒分析到→未知（不動）；
    空出來的位置用清單裡排名最前、還沒持有的補足 n 檔。回測（台股上櫃、美股四組樣本）：比每20日全換年化多約 +5～+15 個百分點、換股次數差不多"""
    n = n or PICK_N
    if not meta or not meta.get('ids'):
        return None
    held = [str(x) for x in meta['ids']]
    es = set(elig)
    keep = [s for s in held if s in es]
    sell = [s for s in held if s not in es and s in analyzed]
    unk = [s for s in held if s not in es and s not in analyzed]
    buy = [s for s in elig if s not in held][:max(0, n - len(keep) - len(unk))]
    return dict(keep=keep, sell=sell, unk=unk, buy=buy, new=keep + unk + buy)


def pick_rebalance_text(rb, days, names):
    if not rb:
        return None
    nm = lambda L: '、'.join(f"{s} {names.get(s, '')}".strip() for s in L) or '無'
    due = days is not None and days >= 10
    return (f"🔄 換股檢查（每10個交易日一次{'；**已到檢查日**' if due else f'；還有 {10 - days} 日' if days is not None else ''}）："
            f"續抱 {len(rb['keep'])} 檔｜**該賣 {len(rb['sell'])} 檔**：{nm(rb['sell'])}｜**該補 {len(rb['buy'])} 檔**：{nm(rb['buy'])}"
            + (f"｜⚠️ 這次沒分析到 {len(rb['unk'])} 檔（先續抱，請把它們一起跑）：{nm(rb['unk'])}" if rb['unk'] else '')
            + '\n\n（只賣掉已不在本月建議清單的股票，還在清單上就算掉出前20也續抱；不到檢查日不用動）')


def save_custom_lists(d):
    try:
        with open(LISTS_FILE, 'w', encoding='utf-8') as f:
            json.dump(d, f, ensure_ascii=False, indent=1)
        return True
    except Exception:  # noqa
        return False


def parse_stocks(txt):
    import re
    return [s.strip().upper() for s in re.split(r'[\n,，、\s]+', txt or '') if s.strip()]


APP_VERSION = '2026-12-10 成分股名單自動從 FMP 更新（S&P500／Nasdaq-100）'   # 部署後看側欄這行，確認 Streamlit 跑的是新版

CSS = """
<style>
.block-container{padding-top:1.4rem}
.tagb{display:inline-block;padding:2px 9px;margin:2px 4px 2px 0;border-radius:10px;font-size:12px}
.bull{color:#00c864;border:1px solid #00c86466}
.bear{color:#ff5555;border:1px solid #ff555566}
.neu{color:#aaa;border:1px solid #aaaaaa55}
.verdict{border-radius:10px;padding:10px 16px;font-weight:700;margin-bottom:10px}
.small{color:#888;font-size:12px}
</style>
"""


def main():
    import streamlit as st
    st.set_page_config(page_title='US技術分析全攻略 · 美股評分系統', page_icon='📊', layout='wide')
    st.markdown(CSS, unsafe_allow_html=True)
    K = CONSTANTS()
    ss = st.session_state
    ss.setdefault('lists', load_custom_lists(K))
    ss.setdefault('stocks_text', '\n'.join(K['SP500_LIST']))
    ss.setdefault('batch', None)
    ss.setdefault('bt_df', None)
    ss.setdefault('ai', {})
    _tok_i = (ss.get('token') or '').strip()
    if _tok_i and ss.get('_idx_tok') != _tok_i:   # 每個 Key 每次開 App 抓一次（12 小時快取）
        ss['_idx_tok'] = _tok_i
        try:
            apply_index_lists(_cached_index_lists(_tok_i))
        except Exception as ex:  # noqa
            INDEX_LIST_SRC['sp500'] = INDEX_LIST_SRC['ndx'] = f'內建清單（{str(ex)[:80]}）'
    ss.setdefault('msg', '')

    def list_choice_changed():
        k = ss['list_choice']
        if k in ALL2000_PARTS:
            # 全美股約2000檔：股價≥10、成交金額≥1000萬美元，依成交金額取前2000檔（同一天只抓一次）
            tok = ss.get('token', '').strip()
            if not tok:
                ss['msg'] = '請先輸入 FMP API Key，才能載入全美股2000檔清單'
                return
            cache = ss.get('all2000')
            if not cache or cache.get('date') != str(dt.date.today()):
                try:
                    uni = fetch_market_universe(tok)
                except Exception as ex:  # noqa
                    ss['msg'] = f'❌ 全美股清單載入失敗：{ex}'
                    return
                cache = {'date': str(dt.date.today()), 'ids': [u['id'] for u in uni], 'names': {u['id']: u['name'] for u in uni}}
                ss['all2000'] = cache
            ids = all2000_part(cache['ids'], ALL2000_PARTS[k])
            ss['stocks_text'] = '\n'.join(ids)
            ss['msg'] = (f"✅ 已載入{k}：{len(ids):,} 檔（全美股 {len(cache['ids']):,} 檔依成交金額排名交錯分成 A／B 兩份，各自可代表全市場）。"
                         f"⏱ 批次分析每檔約需 3～6 次 API 請求，約需 {len(ids) * 4 // RATE_LIMIT_PER_MIN + 1} 分鐘以上")
            return
        src = {'S&P 500': K['SP500_LIST'], 'Nasdaq-100': K['NASDAQ100_LIST'], 'SOX半導體': K['SOX_LIST']}.get(k)
        if src is None:
            src = ss['lists'].get(k, [])
        ss['stocks_text'] = '\n'.join(src)

    # ── 漲幅／成交量前100（全市場約2000檔逐檔查報價）：在畫出輸入框前先把清單換掉 ──
    pending = ss.pop('pending_top100', None)
    if pending:
        tok = ss.get('token', '').strip()
        if not tok:
            ss['msg'] = '請先輸入 FMP API Key'
        else:
            try:
                set_rate_limit(ss.get('rate_limit', 280))
                bar = st.progress(0.0, text='📡 抓取全市場股票池中…')
                res, n_uni = fetch_market_snapshot(
                    tok, progress=lambda i, n: bar.progress(i / n, text=f'📡 全市場報價掃描中：{i}/{n}（限流 {RATE_LIMIT_PER_MIN} 次/分鐘）'))
                bar.empty()
                key = 'pct' if pending == 'gain' else 'volume'
                top = sorted([r for r in res if r[key] is not None], key=lambda r: -r[key])[:100]
                if not top:
                    raise RuntimeError('取得報價但解析不出漲跌幅／成交量欄位')
                ss['stocks_text'] = '\n'.join(r['id'] for r in top)
                t0 = top[0]
                ss['msg'] = (f"✅ 已掃描全市場 {n_uni} 檔，取得今日{'漲幅' if pending == 'gain' else '成交量'}前{len(top)}"
                             f"（最高：{t0['id']} {t0['name']} "
                             + (f"+{t0['pct']:.2f}%）" if pending == 'gain' else f"量={t0['volume']:,.0f} 股）"))
                ss['auto_batch'] = True
            except Exception as ex:  # noqa
                ss['msg'] = f'❌ {ex}'

    # ────────────────────────────── 側邊欄 ──────────────────────────────
    with st.sidebar:
        st.markdown('### 📊 US技術分析全攻略')
        st.caption('朱家泓方法論 · 美股評分系統（POC 分價量表版）　｜　版本 ' + APP_VERSION)
        st.text_input('Financial Modeling Prep API Key', type='password', key='token')
        st.caption('還沒有 Key？到 financialmodelingprep.com 註冊')
        st.caption(f"成分股名單：S&P500 {INDEX_LIST_SRC['sp500']}｜Nasdaq-100 {INDEX_LIST_SRC['ndx']}")
        st.text_input('Polygon（Massive）API Key（選填，🧪 選擇權訊號回測用）', type='password', key='polygon_key')
        lst_names = ['S&P 500', 'Nasdaq-100', 'SOX半導體', *ALL2000_PARTS, *CUSTOM_SLOTS]
        st.selectbox('載入股票清單', lst_names, key='list_choice', on_change=list_choice_changed,
                     format_func=lambda k: k + (f"({len(ss['lists'].get(k, []))})" if k in CUSTOM_SLOTS else
                                                (f"({len(all2000_part(ss['all2000']['ids'], ALL2000_PARTS[k]))})" if k in ALL2000_PARTS and ss.get('all2000') else '')))
        st.text_area('批次股票代號（每行一個或逗號分隔）', key='stocks_text', height=140)
        c1, c2 = st.columns(2)
        save_to = c1.selectbox('存到', [*CUSTOM_SLOTS], label_visibility='collapsed', key='save_to')
        if c2.button('💾 儲存清單', use_container_width=True):
            stocks = parse_stocks(ss['stocks_text'])
            if stocks:
                ss['lists'][save_to] = stocks
                save_custom_lists(ss['lists'])
                ss['msg'] = f'✅ 已存入「{save_to}」（{len(stocks)}檔）'
        days = st.slider('分析天數', 90, 365, 180, 30, key='days')
        use_rt = st.checkbox('🔴 加入盤中即時股價（FMP /quote，每檔多1次API）', value=True, key='use_rt')
        st.caption('以下每勾一項，每檔股票多打1次API：')
        ex_flags = dict(pe=st.checkbox('📐 近3年P/E區間', key='x_pe'),
                        pt=st.checkbox('🎯 分析師目標價（上檔空間、近30日調整；每檔多1～3次API）', key='x_pt'),
                        ev=st.checkbox('🧾 評等升降／內部人買進／流通股數變化（每檔多3～4次API；⚠️三年交叉驗證無效，僅供參考）', key='x_ev'),
                        fq=st.checkbox('💎 財報品質＋P/E位階（ROE、毛利率、自由現金流、應計比率、P/E近3年百分位；每檔多3次API）', key='x_fq'),
                        rev=st.checkbox('📈 近3季營收YoY/QoQ', key='x_rev'),
                        pxyoy=st.checkbox('💹 近3季均價YoY', key='x_pxyoy'),
                        sector=st.checkbox('🏭 類股狀態濾網（所屬類股ETF站上/跌破20、60日均線）', key='x_sector'))
        st.number_input('API 每分鐘上限（Starter 300，保留安全邊界）', 30, 3000, 280, 10, key='rate_limit')
        req_delay = st.number_input('每檔間隔秒數（已有限流器，通常0即可）', 0.0, 5.0, 0.0, 0.1, key='req_delay')
        st.checkbox('📌 批次分析後自動把命中組合股票加入追蹤', value=True, key='auto_track')
        run_batch = st.button('🔍 批次分析', type='primary', use_container_width=True, key='run_batch')
        with st.expander('🌐 全市場分批自動跑（記憶體不夠一次跑完時用）', expanded=False):
            st.selectbox('股票池', ['全美股（約2000檔）', 'S&P 500', 'Nasdaq-100'], key='fm_univ')
            st.number_input('每批檔數', 50, 800, FULL_CHUNK, 50, key='fm_chunk', help='每批算完只留本月建議候選股的完整結果，其他股票丟掉K線只留摘要')
            st.caption('依序分批分析整個股票池（上面勾的API選項一樣適用），最後只保留本月建議候選股，'
                       '「📦 本月建議組合」就是全市場前20檔。全美股約2000檔，自動勾選後每檔約9～12次API（FMP Premium 750次/分約30～40分鐘），時間看每分鐘上限。')
            st.file_uploader('📂 從進度檔接續／合併（可一次選多個檔，例如上市＋上櫃結果檔；上傳後再按開始）', type=['gz', 'json'], key='fm_resume', accept_multiple_files=True,
                             help='全市場分批每跑完一批，畫面會出現「💾 下載進度檔」。App 因記憶體超限重開時，結果會消失；把最後下載的進度檔傳到這裡再按開始，'
                                  '已分析的股票不用重跑（候選股會重新分析，數量少）。全部跑完的結果檔也可以傳，幾分鐘就能還原本月建議組合。')
            st.caption('▶️ 按開始會自動勾選：💎 財報品質、🏭 類股狀態、📈 營收YoY、💹 均價YoY（選股規則都會用到）；🎯 目標價、🧾 評等／內部人不必勾')
            run_full = st.button('🌐 開始全市場分批分析', use_container_width=True, key='run_full', on_click=fm_flags_on)
            _fmm = fm_ckpt_meta() if os.path.exists(FM_CKPT_FILE) else None
            if _fmm:
                if st.button(f"♻️ 還原／接續上次全市場分析（{_fmm.get('time')}，已分析 {_fmm.get('done', 0):,} 檔、候選 {_fmm.get('cand', 0)} 檔）",
                             use_container_width=True, key='fm_restore', on_click=fm_flags_on):
                    run_full = True
                    ss['fm_restore_go'] = True
                else:
                    ss['fm_restore_go'] = False
                st.caption('畫面結果消失但 App 沒有整台重開時可用（伺服器上自動存的進度）；App 整台重開會清掉，要用下載的進度檔')
        cg, cv = st.columns(2)
        if cg.button('🔥 漲幅前100', use_container_width=True, help='全市場約2000檔逐檔查報價，約需7～10分鐘'):
            ss['pending_top100'] = 'gain'
            st.rerun()
        if cv.button('📊 成交量前100', use_container_width=True, help='全市場約2000檔逐檔查報價，約需7～10分鐘'):
            ss['pending_top100'] = 'vol'
            st.rerun()
        if ss['msg']:
            st.caption(ss['msg'])

        with st.expander('📐 分價量表(POC)參數', expanded=False):
            vpp = dict(
                lookback=st.number_input('回看天數', 40, 250, VP_DEFAULTS['lookback'], 10, key='vp_lb'),
                bins=st.number_input('價格區間數', 10, 60, VP_DEFAULTS['bins'], 2, key='vp_bins'),
                shadow_mult=st.number_input('長影線：影線 ≥ 實體 × ', 0.3, 3.0, VP_DEFAULTS['shadow_mult'], 0.1, key='vp_sh'),
                vol_mult=st.number_input('帶量：成交量 > 20日均量 × ', 1.0, 3.0, VP_DEFAULTS['vol_mult'], 0.1, key='vp_vol'),
                body_mult=st.number_input('長K：實體 > 20日平均實體 × ', 1.0, 3.0, VP_DEFAULTS['body_mult'], 0.1, key='vp_body'),
                touch_tol=st.number_input('觸及容忍（區間寬度倍數）', 0.0, 2.0, VP_DEFAULTS['touch_tol'], 0.1, key='vp_tol'),
            )
            st.caption('⚠️ 美股回測中分價量表訊號單獨都沒有超額報酬，僅供參考，不當組合搜尋條件。')

        st.divider()
        st.markdown('**🔬 歷史回測分析（美股，預設全美股約2000檔）**')
        bt_univ = st.selectbox('回測股票池', ['全美股2000-A（約1000檔）', '全美股2000-B（約1000檔）', 'S&P 500', 'Nasdaq-100', 'SOX半導體', '目前輸入框清單'],
                               key='bt_univ', help='全美股＝FMP company-screener：NYSE＋NASDAQ 可交易個股（排除ETF／基金，股價≥10美元、成交金額≥1000萬美元，依成交金額取前2000檔），'
                                    '依成交金額排名交錯分成 A（第1、3、5…名）／B（第2、4、6…名）各約1000檔，記憶體減半；A、B 都能代表全市場，各自跑完六段後可一起載入合併分析')
        bt_workers = st.number_input('回測平行抓取數', 1, 32, 8, 1, key='bt_workers', help='同時抓幾檔；總請求數仍受每分鐘上限控制')
        bt_seg = st.selectbox('回測期間', BT_SEG_OPTIONS, key='bt_seg',
                              help='三年一次跑完資料量太大（容易記憶體不足當掉），改成分六次：每次跑半年，各自下載原始紀錄檔，最後六個檔一起載入合併分析。第7～10段（3～5年前）是加測 2022 空頭用；第11～14段（5～7年前）是加測 2020 疫情崩盤用；第15～20段（7～10年前）是十年回測用')
        if bt_seg == BT_SEG_OPTIONS[0]:
            bt_months = st.number_input('回測天數（月）', 1, 36, 3, 1, key='bt_months')
            bt_off = 0
        else:
            bt_months, bt_off = BT_SEG_MONTHS, (BT_SEG_OPTIONS.index(bt_seg) - 1) * BT_SEG_MONTHS
            st.caption(f'本次評估區間：{bt_off}～{bt_off + BT_SEG_MONTHS} 個月前。每段跑完到「🔬 歷史回測」分頁按「產生回測原始紀錄檔」下載；'
                       '六段都下載後，六個檔一起拖進下方「載入」即可合併分析，多因子／飆股搜尋仍依評估日切成三段（每年一段）驗證。'
                       + ('　⚠️ 第7～10段（約 2021-11～2023-11，含 2022 空頭）是空頭驗證用：股票池是「現在」的美股清單，期間下市的股票不在裡面（存活者偏差，結果偏樂觀）；之後才上市的股票會自動略過。'
                          if 36 <= bt_off < 60 else '')
                       + ('　⚠️ 第11～14段（約 2019-11～2021-11，含 2020 疫情崩盤與 V 型反彈）是崩盤驗證用：存活者偏差更大（期間下市的股票不在裡面）。'
                          if 60 <= bt_off < 84 else '')
                       + ('　⚠️ 第15～20段（約 2016-11～2019-11，含 2018 Q4 急跌）是十年回測用：存活者偏差更大、股價歷史要抓更久；'
                          '記憶體不足時把選項分兩次跑（檔案一起載入會自動合併）。大盤評分卡沒涵蓋到的日期，大盤回撤訊號欄會是空的。'
                          if 84 <= bt_off < 120 else '')
                       + ('　⚠️ 第21～38段（約 2008-03～2017-01）是長期驗證用：**一定要勾「含下市股」**（金融海嘯前後倒閉、被併購的股票很多，不勾報酬會明顯高估）；'
                          '之後才上市的股票會自動略過（顯示「無資料」屬正常）；早年財報欄位可能較少，跑完先確認 F 分數／應計比率有沒有值。'
                          '建議先跑 2008～2009：第37段≈2008/9～2009/3（金融海嘯）、第36段≈2009/3～2009/9（垃圾股大反彈、動能崩盤）、第38段≈2008/3～2008/9、第35段≈2009/9～2010/2；第31段≈2011/8～2012/2（歐債）。'
                          if bt_off >= 120 else '')
                       + '　每筆紀錄會附上當天的大盤回撤訊號（需要先建立🔮大盤評分卡；多抓約5次API），用來模擬「減碼＋選股」。')
        bt_div = st.checkbox('📈 近1季YoY乖離度（股價歷史要抓超過1年，明顯拉長時間）', key='bt_div')
        bt_sector = st.checkbox('🏭 類股狀態濾網（每檔多一次 sector 查詢）', key='bt_sector')
        bt_earn = st.checkbox('📊 財報驚喜／財報跳空（每檔多一次 earnings 查詢）', True, key='bt_earn',
                              help='美股最穩定的異常之一：財報 EPS 優於預期、財報日向上跳空的股票，之後1～3個月常持續走強（PEAD）')
        bt_pt = st.checkbox('🎯 分析師目標價（price-target-news；每檔多1～15次查詢；⚠️三年驗證無效，不建議勾）', False, key='bt_pt',
                            help='⚠️ 2026-11-02 全美股中小型股三年驗證：沒有一項三年都 t≥2（上檔空間大的偏彩券、跌>10%約19%），不建議勾。目標價上檔空間≥20%／≥40%、股價高於目標價、近30日目標價上調／下調。若方案不支援，前20檔都失敗會自動停止抓取')
        bt_ev = st.checkbox('🧾 評等升降／內部人買進／流通股數變化（每檔多3～6次查詢；⚠️2026-10-30 交叉驗證無效，不建議勾）', False, key='bt_ev',
                            help='近30日升評／降評、近90日內部人公開市場買進（1人／≥2人）、流通股數近一年減少≥2%（庫藏股）／增加≥5%（稀釋）。營收驚喜跟財報一起抓、VIX 整次回測抓一次，都不用另外勾')
        bt_fq = st.checkbox('💎 財報品質＋P/E位階（季報三張表；每檔多3次查詢，股價多抓約2年）', False, key='bt_fq',
                            help='2026-11-02 新增（待回測驗證）：P/E 在自己近3年的百分位、P/E<15／≥40倍、近四季虧損、ROE、毛利率年增／連2季年增、'
                                 '自由現金流殖利率、應計比率（淨利−營業現金流）÷總資產。全部用 filingDate 當時已公布的季報。方案不支援季報時，前20檔都失敗會自動停止抓')
        bt_delist = st.checkbox('🪦 加入期間已下市股票（修正存活者偏差；每頁多1次API，清單約多幾百～上千檔）', True, key='bt_delist',
                                help='2026-11-20：FMP /delisted-companies，只收 NYSE／NASDAQ／AMEX 普通股（排除 SPAC、權證、特別股、基金），評估區間開始後才下市、區間結束前已上市的。'
                                     '一樣套用最低股價／成交金額門檻，A／B 依代號交錯分。只對全美股A／B 有效')
        bt_mcap = st.checkbox('🏢 歷史市值（每檔多1次API）', True, key='bt_mcap', help='2026-11-20：每筆紀錄存當天市值（十億美元），用來測大小型股、改用當時市值篩股票池')
        bt_minpx = st.number_input('最低股價（美元，0＝不篩）', 0.0, 1000.0, 10.0, 1.0, key='bt_minpx',
                                   help='評估當天收盤價低於此價的紀錄不收（排除雞蛋水餃股，也省記憶體）')
        bt_liq = st.number_input('最低近20日均成交金額（萬美元，0＝不篩）', 0, 1000000, 1000, 100, key='bt_liq',
                                 help='全美股預設 1000 萬美元：近20日平均成交金額低於此值的評估點不收')
        bt_delay = st.number_input('回測每檔間隔秒數（已有限流器）', 0.0, 5.0, 0.0, 0.1, key='bt_delay')
        run_bt = st.button('🔬 執行歷史回測', use_container_width=True, key='run_bt')
        st.caption('營收YoY用季報，公告延遲以季末+45天估計（非精確申報日）；美股沒有三大法人資料。')
        # 2026-11-20 回測中斷接續（跟台股版同一套）：每跑完 1/3 自動存進度（伺服器＋提供下載），中斷後上傳進度檔從斷點接著跑
        bt_rs = None
        bt_resume = st.file_uploader('📂 接續中斷的回測：上傳「回測進度檔」（回測每跑完 1/3 會出現下載按鈕；段別、股票池、選項會照進度檔，不用重選）',
                                     type=['gz'], key='bt_resume')
        if bt_resume is not None and st.button('▶️ 從進度檔接續回測', use_container_width=True, key='bt_go_resume'):
            bt_rs = 'upload'
        _bm = bt_ck_meta() if os.path.exists(BT_CKPT_FILE) else None
        if _bm:
            st.caption(f"♻️ 伺服器上有未完成的回測進度（{_bm.get('time')}）：{_bm.get('seg')}・{_bm.get('univ')}，已完成 {_bm.get('done')}／{_bm.get('total')} 檔"
                       '（App 重開後會消失，記得下載）')
            _c1, _c2 = st.columns(2)
            if _c1.button('♻️ 接續', use_container_width=True, key='bt_restore'):
                bt_rs = 'server'
            try:
                with open(BT_CKPT_FILE, 'rb') as _fh:
                    _c2.download_button('💾 下載', _fh.read(), file_name=f"美股回測進度_{_bm.get('label') or ''}_{_bm.get('done')}of{_bm.get('total')}.csv.gz",
                                        mime='application/gzip', key='bt_ck_srv', on_click='ignore', use_container_width=True)
            except Exception:  # noqa
                pass
        run_bt = run_bt or bool(bt_rs)
        ups = st.file_uploader('或載入先前匯出的回測原始紀錄（.csv / .csv.gz，可一次選多個檔合併，例如六段各一個；同一段分開勾選跑的檔也可一起載入，會自動合併欄位）',
                               type=['csv', 'gz'], accept_multiple_files=True)
        up_sig = tuple(sorted((u.name, u.size) for u in ups)) if ups else None
        if up_sig and ss.get('bt_loaded_name') != up_sig:
            try:
                with st.spinner(f'載入 {len(ups)} 個檔案中…'):
                    release_bt_state(ss)
                    ss['bt_df'] = load_bt_files(ups)
                    ss['bt_ver'] = ss.get('bt_ver', 0) + 1
                ss['bt_loaded_name'] = up_sig
                ss['bt_seg_label'] = ''
            except Exception as ex:  # noqa
                st.error(f'讀取失敗：{ex}')

        st.divider()
        st.text_input('OpenAI API Key（選填）', type='password', key='openai_key')
        st.selectbox('AI 模型', ['gpt-4o-mini', 'gpt-4o'], key='openai_model')
        st.caption('評分：🟢80+ 積極做多　🔵65-79 可考慮　🟡50-64 觀望　🔴<50 不適合')

    st.title('📊 US技術分析全攻略 · 美股評分分析系統')
    st.caption('多方力道＝DMI（+DI／-DI／ADX／ADXR）評分；回後買上漲、15種進場型態沿用朱家泓《技術分析全攻略》；'
               '資料來源：Financial Modeling Prep；大盤＝SPY')

    token = ss.get('token', '').strip()
    set_rate_limit(ss.get('rate_limit', 280))

    # ────────────────────────────── 批次分析 ──────────────────────────────
    if run_batch or ss.pop('auto_batch', False):
        stocks = parse_stocks(ss['stocks_text'])
        if not token:
            st.error('請輸入 Financial Modeling Prep API Key')
        elif not stocks:
            st.error('請輸入至少一個股票代號')
        else:
            try:
                j = fmp_get('/profile', dict(symbol='AAPL'), token)
                if not (isinstance(j, list) and j):
                    raise RuntimeError('API Key 無效或額度已用完')
            except Exception as ex:  # noqa
                st.error(f'❌ 無法連線至 Financial Modeling Prep API：{ex}')
                st.stop()
            prog = st.progress(0.0, text='批次分析中...')
            logbox = st.empty()
            logs = []

            def _log(msg):
                logs.append(msg)
                logbox.caption('\n\n'.join(logs[-6:]))

            def _prog(i, n):
                prog.progress(i / n, text=f'批次分析中：{i} / {n}')
            results = batch_analyze(stocks, token, days, use_rt, ex_flags, vpp, req_delay, _log, _prog,
                                    names={**K['SP500_NAMES'], **((ss.get('all2000') or {}).get('names') or {})})
            prog.empty()
            logbox.empty()
            ss['batch'] = dict(results=results, extras=ex_flags, vpp=vpp)
            if not results:
                st.error('所有股票均無法取得資料')
            elif ss.get('auto_track', True):
                recs = hit_records(results, K, get_live_combo_stats(ss, K))
                added = append_hit_log(recs)
                ss['msg'] = f'📌 命中組合 {len(recs)} 檔，新增 {added} 筆到追蹤紀錄'

    if run_full:   # 2026-11-06 全市場分批自動跑
        if not token:
            st.error('請輸入 Financial Modeling Prep API Key')
        else:
            fmu = ss.get('fm_univ', '全美股（約2000檔）')
            names = dict(K['SP500_NAMES'])
            if fmu.startswith('全美股'):
                cache = ss.get('all2000')
                if not cache or cache.get('date') != str(dt.date.today()):
                    try:
                        uni = fetch_market_universe(token)
                        cache = {'date': str(dt.date.today()), 'ids': [u['id'] for u in uni], 'names': {u['id']: u['name'] for u in uni}}
                        ss['all2000'] = cache
                    except Exception as ex:  # noqa
                        cache = None
                        st.error(f'❌ 全美股清單載入失敗：{ex}')
                stocks = list(cache['ids']) if cache else []
                names.update((cache or {}).get('names') or {})
            else:
                stocks = list(K['SP500_LIST'] if fmu == 'S&P 500' else K['NASDAQ100_LIST'])
            if stocks:
                ss['batch'] = None
                gc.collect()
                prog = st.progress(0.0, text='🌐 全市場分批分析中...')
                logbox = st.empty()
                logs = []

                def _log(msg):
                    logs.append(msg)
                    logbox.caption('\n\n'.join(logs[-6:]))

                def _prog(i, n):
                    prog.progress(min(1.0, i / n), text=f'🌐 全市場分批分析中：{i} / {n}')
                # 2026-11-12 進度檔：上傳了就接續；每批跑完提供下載
                _resume = None
                if ss.get('fm_restore_go') and not ss.get('fm_resume') and os.path.exists(FM_CKPT_FILE):   # ♻️ 伺服器端進度
                    try:
                        with open(FM_CKPT_FILE, 'rb') as fh:
                            _resume = fm_ckpt_load(fh)
                        if _resume.get('stocks'):
                            stocks = list(stocks) + [x for x in _resume['stocks'] if x not in set(map(str, stocks))]   # 2026-11-12 股票池取聯集：上傳上市檔＋選上市＋上櫃 → 只接著跑上櫃
                        st.info(f"♻️ 從伺服器上的進度接續：已分析 {len(_resume.get('done') or []):,}／{len(stocks):,} 檔")
                    except Exception as _ex:  # noqa
                        _resume = None
                if ss.get('fm_resume'):
                    try:
                        _fs = ss['fm_resume'] if isinstance(ss['fm_resume'], list) else [ss['fm_resume']]
                        for _f in _fs:
                            _f.seek(0)
                        _resume = fm_ckpt_merge([fm_ckpt_load(_f) for _f in _fs])
                        if _resume.get('stocks'):
                            stocks = list(stocks) + [x for x in _resume['stocks'] if x not in set(map(str, stocks))]   # 2026-11-12 股票池取聯集：上傳上市檔＋選上市＋上櫃 → 只接著跑上櫃
                        st.info(f"📂 從進度檔接續：已分析 {len(_resume.get('done') or []):,}／{len(stocks):,} 檔，候選股 {len(_resume.get('cand_ids') or [])} 檔會重新分析")
                    except Exception as _ex:  # noqa
                        _resume = None
                        st.warning(f'進度檔讀取失敗，改成從頭跑：{_ex}')
                _ckbox = st.empty()
                _ckn = [0]

                def _on_batch(state, k, nb):
                    _ckn[0] += 1
                    data = fm_ckpt_bytes(state)
                    ss['fm_ckpt_last'] = data
                    fm_ckpt_save(data, len(state['done']), len(state['cand_ids']))
                    _ckbox.download_button(f'💾 下載進度檔（第 {k}/{nb} 批完成，已分析 {len(state["done"]):,} 檔；App 重開後上傳可接續）', data=data,
                                           file_name=f'全市場進度_{_univ_tag()}_{dt.date.today():%Y%m%d}_{len(state["done"])}檔.json.gz', mime='application/gzip',
                                           key=f'fm_ck_{_ckn[0]}_{int(time.time())}', on_click='ignore', use_container_width=True)
                # 2026-11-12 本月建議要用的財報品質（毛利率年減排除、營運雙優等）一律打開
                ex_flags = dict(ex_flags, **{k: True for k in FM_REQUIRED_FLAGS})   # 2026-12-05 選股規則用到的資料全部打開
                cands, pool = full_market_analyze(stocks, token, days, use_rt, ex_flags, vpp, req_delay, K,
                                                  int(ss.get('fm_chunk') or FULL_CHUNK), _log, _prog, names=names, resume=_resume, on_batch=_on_batch)
                prog.empty()
                logbox.empty()
                ss['batch'] = dict(results=cands, extras=ex_flags, vpp=vpp, pool=pool + cands,
                                   full=dict(n=len(stocks), ok=len(pool) + len(cands), cand=len(cands)))
                if not cands:
                    st.error('全市場沒有本月建議候選股（或所有股票都抓不到資料）')
                elif ss.get('auto_track', True):
                    recs = hit_records(cands, K, get_live_combo_stats(ss, K))
                    added = append_hit_log(recs)
                    ss['msg'] = f'📌 候選股命中組合 {len(recs)} 檔，新增 {added} 筆到追蹤紀錄'

    # ────────────────────────────── 歷史回測 ──────────────────────────────
    if run_bt:
        if not token:
            st.error('請先輸入 Financial Modeling Prep API Key')
        else:
            bt_names = dict(K['SP500_NAMES'])
            _prior, _rm = None, None
            if bt_rs:   # 2026-11-20 接續中斷的回測
                try:
                    if bt_rs == 'server':
                        with open(BT_CKPT_FILE, 'rb') as _fh:
                            _prior, _rm = bt_ck_load(io.BytesIO(_fh.read()))
                    else:
                        _prior, _rm = bt_ck_load(bt_resume)
                    bt_univ, bt_months, bt_off = _rm['univ'], int(_rm['months']), int(_rm['off'])
                    bt_seg = _rm['seg'] if _rm.get('seg') in BT_SEG_OPTIONS else BT_SEG_OPTIONS[0]
                    _o = _rm.get('opts') or {}
                    bt_div, bt_sector, bt_earn, bt_pt, bt_ev, bt_fq = (bool(_o.get(k_)) for k_ in ('div', 'sector', 'earn', 'pt', 'ev', 'fq'))
                    bt_mcap, bt_delist = bool(_o.get('mcap')), bool(_o.get('delist'))
                    bt_minpx, bt_liq = float(_o.get('minpx', bt_minpx)), _o.get('liq', bt_liq)
                    bt_names.update(_rm.get('names') or {})
                    st.info(f"📂 接續回測：{_rm.get('seg')}・{bt_univ}，已完成 {len(_rm.get('done_ids') or []):,}／{_rm.get('total')} 檔（{len(_prior):,} 筆），只跑剩下的")
                    if _rm.get('date') and _rm['date'] != str(dt.date.today()):
                        st.caption(f"ℹ️ 進度檔是 {_rm['date']} 跑的，今天接續時評估區間會往後移幾天（影響很小；合併時重複的日期會自動去重）")
                except Exception as _ex:  # noqa
                    st.error(f'進度檔讀取失敗，改成從頭跑：{_ex}')
                    _prior, _rm = None, None
            if _rm and _rm.get('ids'):
                univ = list(_rm['ids'])   # 接續：用進度檔記錄的股票池（全美股清單每天會變）
            elif bt_univ.startswith('全美股'):
                try:
                    with st.spinner('📡 抓取全美股股票池（company-screener）中…'):
                        uni = fetch_market_universe(token)
                    univ = all2000_part([u['id'] for u in uni], 1 if '-B' in bt_univ else 0)
                    bt_names.update({u['id']: u['name'] for u in uni})
                    if bt_delist:   # 2026-11-20 存活者偏差修正：加入評估區間開始後才下市的股票
                        _ws = _ds(dt.date.today() - dt.timedelta(days=int((bt_off + bt_months) * 30.44)))
                        _we = _ds(dt.date.today() - dt.timedelta(days=int(bt_off * 30.44)))
                        with st.spinner('🪦 抓取已下市股票清單中…'):
                            _dl = [u for u in fetch_delisted(token, _ws, _we) if u['id'] not in set(univ)]
                        _dl = sorted(_dl, key=lambda u: u['id'])[(1 if '-B' in bt_univ else 0)::2]
                        univ = list(univ) + [u['id'] for u in _dl]
                        bt_names.update({u['id']: u['name'] for u in _dl})
                        st.caption(f'🪦 加入已下市股票 {len(_dl):,} 檔（{_ws}～今天之間下市）')
                except Exception as ex:  # noqa
                    st.error(f'❌ 抓取全美股股票池失敗：{ex}')
                    st.stop()
            else:
                univ = {'S&P 500': K['SP500_LIST'], 'Nasdaq-100': K['NASDAQ100_LIST'], 'SOX半導體': K['SOX_LIST'],
                        '目前輸入框清單': parse_stocks(ss['stocks_text'])}[bt_univ]
            st.caption(f'回測股票池：{bt_univ}，共 {len(univ):,} 檔'
                       + ('（約需 11～15 分鐘；回測月數拉長時記憶體用量也會增加，建議搭配流動性門檻）' if len(univ) > 1000 else ''))
            # 先釋放上一段回測留在 session 的資料，避免第2、3段跑的時候記憶體疊加而當掉
            release_bt_state(ss)
            _seg_lab = '' if bt_seg == BT_SEG_OPTIONS[0] else (re.search(r'第\d+段', bt_seg) or [''])[0]
            _meta0 = dict(v=1, mkt='US', seg=bt_seg, label=_seg_lab, months=int(bt_months), off=int(bt_off), univ=bt_univ,
                          ids=[str(x) for x in univ], names={str(x): bt_names.get(x, '') for x in univ if bt_names.get(x)},
                          total=len(univ), date=str(dt.date.today()),
                          opts=dict(div=bool(bt_div), sector=bool(bt_sector), earn=bool(bt_earn), pt=bool(bt_pt), ev=bool(bt_ev), fq=bool(bt_fq),
                                    minpx=float(bt_minpx), liq=bt_liq, mcap=bool(bt_mcap), delist=bool(bt_delist)))
            _ckbox = st.empty()
            _ckn = [0]
            _utag = re.sub(r'[^0-9A-Za-z\u4e00-\u9fff&+-]', '', str(bt_univ))[:20]

            def _bt_ck_dl(data, meta, txt):
                _ckn[0] += 1
                _ckbox.download_button(txt, data=data, mime='application/gzip', use_container_width=True, on_click='ignore',
                                       file_name=f"美股回測進度_{_seg_lab or '自訂'}_{_utag}_{meta['done']}of{meta['total']}_{dt.date.today():%Y%m%d}.csv.gz",
                                       key=f'bt_ck_{_ckn[0]}_{int(time.time())}')

            def _on_part(k, parts, n, total, frames, done_ids):
                meta = dict(_meta0, done=n, done_ids=done_ids)
                data = bt_ck_bytes(frames, meta)
                if data:
                    bt_ck_save(data, meta)
                    _bt_ck_dl(data, meta, f'💾 下載回測進度檔（{k}/{parts} 完成：{n:,}／{total:,} 檔）— 中斷後在左側「📂 接續中斷的回測」上傳，從這裡接著跑')
            prog = st.progress(0.0, text='🔬 歷史回測執行中...')
            det = st.empty()

            last_sid = {'v': ''}

            def onp(i, total, saved, failed, sid, note=None):
                if sid:
                    last_sid['v'] = sid
                prog.progress(min(1.0, i / max(total, 1)),
                              text=f'🔬 歷史回測執行中（{bt_seg if bt_seg != BT_SEG_OPTIONS[0] else f"過去{bt_months}個月"}）：{i} / {total}')
                det.caption((f'最近完成：{last_sid["v"]}　' if i < total else '完成　') + f'已存 {saved:,} 筆　失敗 {failed} 檔'
                            + (f'　｜{note}' if note else ''))
            df, stt = run_backtest(token, univ, int(bt_months), bt_div, bt_sector, bt_liq * 10000, vpp, include_mcap=bt_mcap,
                                   delay=bt_delay, on_progress=onp, names=bt_names, workers=int(bt_workers), min_px=float(bt_minpx),
                                   end_offset_months=bt_off, include_earn=bt_earn, include_pt=bt_pt, include_ev=bt_ev,
                                   include_fq=bt_fq, skip_ids=(_rm or {}).get('done_ids'), prior=_prior, on_part=_on_part)
            del _prior
            if stt.get('done_n', 0) >= stt.get('total', 0):
                bt_ck_clear()   # 跑完了：伺服器上的進度不再需要
                _ckbox.empty()
            elif len(df):   # 中途停止：存一份到停下來的地方，之後可接續
                _m = dict(_meta0, done=int(stt.get('done_n') or 0), done_ids=stt.get('done_ids') or [])
                _d = bt_ck_bytes([frame_arrays(df)], _m)
                if _d:
                    bt_ck_save(_d, _m)
                    _bt_ck_dl(_d, _m, f"💾 下載回測進度檔（停在 {_m['done']:,}／{_m['total']:,} 檔）— 之後在左側「📂 接續中斷的回測」上傳接著跑")
            ss['bt_seg_label'] = _seg_lab
            prog.empty()
            if stt.get('stopped'):
                st.warning(f"⚠️ 回測提前結束：{stt['stopped']}")
            if stt.get('pt_err'):
                st.warning('⚠️ ' + stt['pt_err'])
            for k_ in ('ev_err', 'fq_err', 'vix_err'):
                if stt.get(k_):
                    st.warning('⚠️ ' + stt[k_])
            if stt.get('bm_err'):
                st.warning(f"⚠️ 這次回測抓不到大盤(SPY)資料，相對強弱／大盤濾網不會出現：{stt['bm_err']}")
            if not len(df):
                st.error(f"❌ 這次回測沒有產生任何評估紀錄（{stt['total']}檔裡失敗了{stt['failed']}檔）。最常見的失敗原因："
                         + '；'.join(stt['top_fail'])
                         + '。常見排查：API Key 是否正確／方案每日額度／方案是否支援 historical-price-eod。')
            else:
                ss['bt_df'] = store_bt_df(df)
                ss['bt_ver'] = ss.get('bt_ver', 0) + 1
                ss['bt_loaded_name'] = None
                det.caption(f"回測完成：{stt['saved']:,} 筆評估紀錄，失敗 {stt['failed']} 檔")

    tab_batch, tab_track, tab_bt, tab_mp, tab_opt = st.tabs(['📋 批次分析', '📈 命中追蹤', '🔬 歷史回測', '🔮 大盤預測', '🧪 選擇權訊號'])
    with tab_batch:
        render_batch(st, ss, K)
    with tab_track:
        render_tracking(st, ss, K)
    with tab_bt:
        render_backtest(st, ss, K)
    with tab_mp:
        render_market_pred(st, ss, K)
    with tab_opt:
        render_options_bt(st, ss, K)


# ────────────────────────────────────────────────────────────────────
def get_live_combo_stats(ss, K):
    """有回測資料時，算一次所有指定組合的即時統計並快取（回測資料換了才重算）"""
    df = ss.get('bt_df')
    if df is None or not len(df):
        return None
    mp = float(ss.get('an_minpx', ANALYSIS_DEFAULTS['min_px']))
    wq = WINSOR_OPTIONS.get(ss.get('an_wins'), ANALYSIS_DEFAULTS['wq'])
    sig = (ss.get('bt_ver'), id(df), len(df), mp, wq)
    if ss.get('live_stats_sig') != sig:
        combos = K['STOCK_PICK_COMBOS'] + K['PINNED_COMBOS'] + K['MOONSHOT_COMBOS']
        dw, draw, _, _ = prep_analysis_df(add_derived(df), mp, wq)
        ss['live_stats'] = compute_live_combo_stats(dw, combos, moon_df=draw)
        ss['live_stats_sig'] = sig
    return ss['live_stats']


def render_batch(st, ss, K):
    B = ss.get('batch')
    if not B or not B['results']:
        st.info('在左側輸入 FMP API Key 與美股代號，點擊「🔍 批次分析」即可開始。')
        st.markdown('#### 📘 每月操作流程（2026-11-06 回測定案的做法）')
        st.markdown('1. **🔮 更新大盤評分卡（每月一次）**　「🔮 大盤預測」按「執行大盤預測回測」。持股偏好預設「報酬優先」，減碼規則由評分卡依16年回測自動挑。\n2. **📦 選出本月20檔**　左側「🌐 全市場分批自動跑」選全美股（約2000檔）、S&P 500 或 Nasdaq-100 → 開始 → 「📦 本月建議組合」就是全市場前20檔 → 按「📥 主力組合存成我的清單4」開始監控報酬。（也可以手動：清空清單4 → 分批跑、每批按「➕ 累加」→ 載入清單4再跑一次）　選股規則：命中 S 或 W、排除毛利率年減／近20日平淡／中期弱勢（12-1月輸大盤≥20%），依多方力道取前20檔。\n3. **⚖️ 決定總持股**　看批次分析上方「📋 大盤指引」的建議持股％：3個回撤訊號（風險模型第1級、SPY跌破60日線、VIX急升）全亮 → 持股減半。**⚠️ 減碼照規則就好，不要自己提早或加碼減碼**（2022空頭逐日驗證：3個訊號多半亮在階段低點附近，之後20日大盤平均反而 +1.1%，減碼讓選股組合少賺、回撤也沒變小；這條規則是依16年大盤回測選的，2008／2020 這種一路崩的行情才有用）。20檔等權重分配這筆資金。\n4. **⏳ 持有與換股（每兩週檢查）**　每10個交易日重跑一次：持股還在本月建議清單上（不必前20）就續抱，掉出清單的賣掉，用新名單裡排名最前、還沒持有的補足20檔（📍 組合報酬監控下方的「🔄 換股檢查」會直接列出，按「套用換股」更新清單4）。不要每天跟著新名單換（名單每天約變動25～30%，換股成本會吃掉報酬）。不設個股停損（回測停損反而虧更多）；回撤風險靠調整總持股控制。（2026-11-08 回測：比每20日全換年化多約 +5～+15 個百分點、換股次數差不多；2022 空頭約少1點；改成只買10檔回撤變深、報酬沒變好）\n5. **📍 每天／每週檢查**　跑批次分析看「📋 大盤指引」的 🛡️ 回撤風險與「📅 近60日回撤訊號紀錄」，以及本月建議裡的 📍 組合報酬監控（累計、對大盤超額）。')
        st.caption('回測三年偏多頭、部分樣本內、有存活者偏差，實際報酬通常會打折；以 📍 組合報酬監控的實際結果為準。')
        return
    results, exf, vpp = B['results'], B['extras'], B['vpp']
    if B.get('full') and ss.get('fm_ckpt_last'):
        st.download_button('💾 下載本次全市場結果檔（App 重開後在「🌐 全市場分批自動跑」上傳，幾分鐘就能還原本月建議組合）', data=ss['fm_ckpt_last'],
                           file_name=f'全市場結果_{_univ_tag()}_{dt.date.today():%Y%m%d}.json.gz', mime='application/gzip', key='fm_ck_final', on_click='ignore')
    if B.get('full'):
        st.info(f"🌐 全市場分批自動跑：分析 {B['full']['n']:,} 檔（成功 {B['full']['ok']:,} 檔），只保留本月建議候選股 {B['full']['cand']} 檔的完整結果；"
                '其他股票只用來算大盤溫度計。下方摘要表只列候選股，「📦 本月建議組合」直接就是全市場前20檔。')
    live = get_live_combo_stats(ss, K)
    if live:
        st.caption('🧮 命中組合的 t值／勝率／飆股比例：使用本次程式內的回測即時計算（t值為同日調整，括號內為5/10/20日中最高的t）。')
    else:
        st.caption('🧮 命中組合的 t值／勝率／飆股比例：尚未跑回測，先用回測記錄值（選股型 S 為 2023-10～2026-09 三年回測；沒進榜的組合沒有 t 值）；跑過回測或載入回測紀錄後會改用即時計算。')
    df = summary_frame(results, exf, K, live)
    _reg = batch_market_regime(results)
    if _reg:
        (st.warning if _reg == 2 else st.info)(regime_banner(_reg))
    _ml, _mt, _kp = market_panel_lines(B.get('pool') or results, K)
    (st.success if _ml[-1].startswith('🟢') else st.error if _ml[-1].startswith('🔴') else st.info)('\n\n'.join(_ml))
    with st.expander('📋 大盤指引（白話解讀與觀察重點）', expanded=True):
        st.markdown('\n\n'.join(market_guide_lines(_mt, _kp, next((r.get('mkt_pred') for r in results if r.get('mkt_pred')), None))))
    _mpr0 = next((r.get('mkt_pred') for r in results if r.get('mkt_pred')), None)
    _hf = dd_history_frame((_mpr0 or {}).get('hist'))
    if _hf:
        with st.expander(f'📅 近{DD_HIST_N}個交易日回撤訊號紀錄（每個訊號哪天亮、建議持股怎麼變）', expanded=False):
            st.caption('最近一次亮起（由暗轉亮）：' + ('、'.join(f'{k} {v}' for k, v in _hf[1].items()) or '目前都沒亮')
                       + '。百分位用評分卡完整歷史分布；建議持股依目前選的持股偏好')
            st.dataframe(_hf[0], hide_index=True, use_container_width=True, height=360)
    if '組合型態' in df.columns and len(df):
        _bc = st.columns(len(STYLE_LISTS))
        for (_sty, _ln), _c in zip(STYLE_LISTS, _bc):
            _ids = [str(x) for x in df.loc[df['組合型態'] == COMBO_STYLE_ICON[_sty], '股票']]
            if _c.button(f"{COMBO_STYLE_ICON[_sty]} 一鍵加入「{_ln}」（{len(_ids)}檔）", key=f'add_style_{_sty}',
                         disabled=not _ids, use_container_width=True):
                _n = add_to_custom_list(ss['lists'], _ln, _ids)
                save_custom_lists(ss['lists'])
                st.success(f"✅ 已加入「{_ln}」：新增 {_n} 檔（重複的略過），清單共 {len(ss['lists'][_ln])} 檔")

    with st.expander(f"「指定組合命中」編號對照：[選股型] S1~S{len(K['STOCK_PICK_COMBOS'])}　／　[高勝率] #1~#{len(K['PINNED_COMBOS'])}　／　[高標股] M1~M{len(K['MOONSHOT_COMBOS'])}"):
        st.caption('S＝選股型：2023-10～2026-09 美股三年回測（分六個半年），每一年扣掉同一天大盤後都仍有超額報酬（依日 t≥2）、六個半年至少五個為正，最值得看（約每20日 +1.0～1.5%）；S6～S8 為 2026-10-22 用全美股2000-B 新增（含高特有波動／高Beta／類股動能，波動較大，S8 需勾類股濾網），2026-10-30 已在另一批股票交叉驗證（S1～S8 超額報酬全部為正）；S9 為 2026-11-03 新增（營運雙優＋高Beta，需勾「💎 財報品質」）；⚠️ 進攻型：2026-11-04 第三批股票驗證超額 +0.88%，但 2024-11～2025-10 那一年失效、跌>10% 約兩成，可搭配移動停利10%。'
                   '#＝高勝率；標 ⏱ 的是擇時型（含布林低檔／大盤或類股跌破均線），勝率主要來自大盤反彈，適合判斷大盤落底，不適合當選股依據。'
                   '⚠️ #、M 的歷史統計是 2026-09-21 美股回測（舊版分價量表、夜星未限高檔）記錄的。')
        t0 = pd.DataFrame([{'編號': f'S{i + 1}', '條件組合': '＋'.join(c),
                            '回測記錄(三年，2026-09-30)': format_stockpick_stats(K['STOCK_PICK_STATS'].get(' ＋ '.join(c)))}
                           for i, c in enumerate(K['STOCK_PICK_COMBOS'])])
        st.dataframe(t0, hide_index=True, use_container_width=True)
        t1 = pd.DataFrame([{'編號': f'#{i + 1}', '類型': combo_type_label(c), '條件組合': '＋'.join(c),
                            '歷史勝率': format_winrates(K['PINNED_COMBO_WINRATES'].get(' ＋ '.join(c)))}
                           for i, c in enumerate(K['PINNED_COMBOS'])])
        t2 = pd.DataFrame([{'編號': f'M{i + 1}', '條件組合': '＋'.join(c),
                            '歷史飆股統計': format_moonshot_stats(K['MOONSHOT_COMBO_STATS'].get(' ＋ '.join(c)))}
                           for i, c in enumerate(K['MOONSHOT_COMBOS'])])
        st.dataframe(t1, hide_index=True, use_container_width=True, height=240)
        st.dataframe(t2, hide_index=True, use_container_width=True, height=240)
        st.caption(f"🔵 W＝回測高勝率（{len(K.get('BT_WIN_COMBOS', []))}組，青色）：三年六段回測任一天期勝率>55%，且三年各自依日 t≥2；標 ⏱ 的是擇時型。"
                   f"　🔴 F＝回測飆股（{len(K.get('BT_HOT_COMBOS', []))}組，粉紅色）：10/20日飆股比例≥3倍基準、飆股次數≥10，且三段飆股比例都≥2倍基準。摘要表每類只顯示最強的{BT_HIT_SHOW}個，其餘以 +N 表示。"
                   "　🔢 命中類別數＝S/#/M/W/F 五類中命中幾類；同類組合常共用同一訊號，類別數比總命中數更能反映強度（回測：≥3類 台股20日超額約+2~4%、美股+0.6~1.8%，但波動也較大）。"
                   "　🏷️ 組合型態（依命中類別組合分級）：" + '　'.join(f"{COMBO_STYLE_ICON[k]}＝{'、'.join(c for c, v in COMBO_STYLE_RULES.items() if v == k)}（{COMBO_STYLE_NOTE[k]}）" for k in ('進攻', '穩健', '彩券')) + "；其他組合不標示。")
        tw_ = pd.DataFrame([{'編號': f'W{i + 1}', '類型': combo_type_label(c), '條件組合': '＋'.join(c),
                             '三年回測': '　'.join(f"{h}日 勝率{e['win']}% t={e['t']}" for h, e in sorted(K['BT_WIN_STATS'].get(' ＋ '.join(c), {}).items(), key=lambda kv: int(kv[0])))}
                            for i, c in enumerate(K.get('BT_WIN_COMBOS', []))])
        tf_ = pd.DataFrame([{'編號': f'F{i + 1}', '條件組合': '＋'.join(c),
                             '三年回測': format_moonshot_stats(K['BT_HOT_STATS'].get(' ＋ '.join(c)))}
                            for i, c in enumerate(K.get('BT_HOT_COMBOS', []))])
        st.dataframe(tw_, hide_index=True, use_container_width=True, height=240)
        st.dataframe(tf_, hide_index=True, use_container_width=True, height=240)

    # 2026-11-20 📅 每月因子選股（中期動能＋財報品質，20檔等比）
    _rk = _ds(dt.date.today())   # 2026-11-22 大盤狀態（SPY，每天查一次）
    if ss.get('_mkt_regime_day') != _rk:
        try:
            _bm = fetch_price(BENCHMARK_ID, ss.get('token', '').strip() or ss.get('api_key', '').strip(), 1250)
            ss['_mkt_regime'] = spy_regime([x['close'] for x in _bm], [x['date'] for x in _bm])
            ss['_spy_tv'] = spy_trend_vol([x['close'] for x in _bm])   # 2026-11-28 趨勢×波動
            try:   # 2026-12-08 🧭 依局勢配置：QQQ 近 60 日相對 SPY
                _qb = fetch_price('QQQ', ss.get('token', '').strip() or ss.get('api_key', '').strip(), 130)
                _qc, _sc = [x['close'] for x in _qb], [x['close'] for x in _bm]
                ss['_qqq_rel60'] = ((_qc[-1] / _qc[-61]) / (_sc[-1] / _sc[-61]) - 1) * 100 if len(_qc) > 61 and len(_sc) > 61 else None
            except Exception:  # noqa
                ss['_qqq_rel60'] = None
        except Exception as _e:  # noqa
            ss['_mkt_regime'] = ('正常', f'SPY 抓取失敗（{str(_e)[:60]}），視為正常')
        ss['_mkt_regime_day'] = _rk
    _reg, _reginfo = ss.get('_mkt_regime', ('正常', ''))
    if ss.get('_risk_lights_day') != _rk:   # 2026-11-23 外部風險燈（每天查一次，約11次API）
        try:
            ss['_risk_lights'] = risk_lights_fetch(ss.get('token', '').strip() or ss.get('api_key', '').strip())
        except Exception as _e:  # noqa
            ss['_risk_lights'] = dict(err=str(_e)[:60])
        ss['_risk_lights_day'] = _rk
    # 2026-12-05 全市場分批：因子選股改在「全部股票」排名（以前只在命中 S／W 的候選股裡排）
    _dff = lite_factor_frame((ss.get('batch') or {}).get('pool') or [], K) if (ss.get('batch') or {}).get('full') else df
    if _dff is None or not len(_dff):
        _dff = df
    _fp, _nac = factor_picks(_dff, regime=_reg, excl_weak=bool(ss.get('factor_weakx', FACTOR_WEAK_EXCL)),
                             univ=ss.get('factor_univ', FACTOR_UNIVS[0]))
    if _fp is not None and len(_fp):
        with st.expander(f'📅 每月因子選股（半年動能＋應計比率低，前 {len(_fp)} 檔、等比、每月換一次）', expanded=True):
            st.markdown(f"**大盤狀態：{ {'正常': '🟢 正常', '急跌': '🔴 急跌', 'V反彈': '🟡 急跌後反彈期'}.get(_reg, _reg)}**（{_reginfo}）— "
                        + ('已套用 **F分數≥6** 門檻' if _fp.attrs.get('f_applied') else
                           ('急跌／V反彈期間 **暫停 F≥6 門檻**（崩盤後領漲的常是財報差的股票）' if _reg != '正常' else
                            '⚠️ 多數股票沒有 F 分數（沒勾「💎 財報品質」），**未套用 F≥6 門檻**')))
            st.radio('選股範圍', FACTOR_UNIVS, key='factor_univ', horizontal=True,
                     help='19 段回測（2017～2026）全期約年化／平均回撤／最差回撤：全市場 +23.8%／−12.3%／−31.1%；排除⚠️高風險 +27.9%／−10.2%／−28.4%；'
                          'S&P500＋NDX 內 +26.3%／−8.8%／−25.6%；Nasdaq-100 內 前10 +23.5%／−9.3%／−27.8%（2022 空頭 −47%）。後兩者用目前成分股回測，有存活者偏差')
            # 2026-12-08 排除容易跌的三種因子股
            st.checkbox('🧹 排除「距52週高點≤5%」「低Beta<0.8」「近20日最大單日漲幅<3%」的股票（由下一名遞補；⚠️ 只在 2023 以後有效）', value=bool(ss.get('factor_weakx', FACTOR_WEAK_EXCL)),
                        key='factor_weakx', help='⚠️ 預設不勾：2023 以後 7 段都變好（2024-26 年化 +29→+38%），但 2017～2022 的 12 段有 9 段變差，19 段只有 10 段較好，屬於近幾年的風格，不夠穩定。用 🧺 操作模式回測持續觀察')
            if (_fp['⚠️高風險'] == '⚠️').any():
                st.caption(f"⚠️高風險＝回撤大又報酬差的組合（樂透股＋高Beta、高Beta＋中期弱勢、強於大盤≥10%＋現金流為負、現金流為負＋跳空、高波動＋高Beta），"
                           f"這次有 {(_fp['⚠️高風險'] == '⚠️').sum()} 檔。19 段回測：權重減半回撤平均只少 0.6pp、不買少 1.1pp，效果小，僅供參考（可考慮該檔權重減半）。")
            if _fp.attrs.get('weak_n'):
                st.caption(f"🧹 已排除 {_fp.attrs['weak_n']} 檔近高點／低Beta／平淡的股票。注意：因子股本來就約一半會跌（賺錢靠少數大漲股），排除後下跌比例差不多，改善的是平均報酬。")
            st.markdown(risk_lights_text(ss.get('_risk_lights')))
            _sl = semi_lead_text(ss.get('_risk_lights'))
            if _sl:
                st.markdown(_sl)
            st.markdown(spy_trend_vol_text(ss.get('_spy_tv')))
            st.caption('2026-11-20 新做法：台股 B方案那種追短線強勢股在美股無效（強勢股短線反而拉回），美股有效的是中期動能＋財報品質。'
                       '兩段樣本外驗證：20檔 年化約 30%（2017–19）／22%（2022–26），同股票池等權 14%／11%；最大回撤約 −21%／−37%（比大盤深）。'
                       '**每月換一次、20檔等比**（10檔回撤 −43% 太深；依排名加權只在一段有幫助；加 S／W 命中組合篩選兩段都變差）。'
                       '🔻動能回檔＝中期強勢股剛好回檔（近5日跌≥8% 或 布林下緣），之後60日超額較高，換股時可優先買／先買。'
                       f'同類股（FMP sector）最多 {FACTOR_SEC_CAP} 檔，超過的跳過、往下遞補（十年回測報酬略升、回撤持平或略淺，避免 2026/10～11 那種 12 檔軟體股一起崩）。'
                       'F分數＝Piotroski 財報健康度（0～9）：<6 標 ⚠️（回測：只買 F≥6 回撤較淺但報酬略低，所以只提醒）；「↓轉差」＝最新財報從≥6 掉到<6，之後60日平均落後大盤 1.6pp，下次換股可優先換掉。'
                       '🚀修正期強勢＝大盤跌破60日線時，中期＋半年都強、近10天急跌過≥8% 但仍強於大盤（W13＋W16＋W14）：歷史上最常見的飆股起漲型態，之後60日超額約 +8～+10%，短線跌8% 不要急著賣。'
                       '⚠️飆股過熱＝近60日已漲≥50%、CMF 或 +DI 偏高（前20%）但近3日沒爆量：之後續航較弱，只提醒不排除，可少買或下次換股優先換掉。'
                       '排名是在這次分析的股票裡算：請用全美股A／B 這類大股票池，並勾「💎 財報品質＋P/E位階」。只有兩段樣本，實際預期年化約 18～25%。')
            if _nac < max(5, len(_dff) * 0.3):
                st.warning(f'⚠️ 只有 {_nac}／{len(_dff)} 檔有應計比率（沒勾「💎 財報品質＋P/E位階」？），目前排名主要只看半年動能，回撤會比較深')
            _fc = [c for c in ('排名', '🔻動能回檔', '🚀修正期強勢', '⚠️飆股過熱', '⚠️高風險', '股票', '名稱', '類股', '股價', '因子分數', 'F分數', '半年動能(勝大盤pp)', '應計比率%', '權重%') if c in _fp.columns]
            st.dataframe(_fp[_fc], hide_index=True, use_container_width=True)
            _dip = _fp[_fp['🔻動能回檔'] == '🔻']
            if len(_dip):
                st.markdown('🔻 **正在回檔的中期強勢股**（可優先買）：' + '、'.join(f"{r['股票']} {r['名稱']}" for _, r in _dip.iterrows()))
            # 2026-12-04 🧭 選擇權風險體檢（Massive 快照；只提醒）
            _pgk = (ss.get('polygon_key') or '').strip()
            _oc1, _oc2 = st.columns([1, 3])
            if _oc1.button('🧭 選擇權風險體檢', key='optrisk_run', disabled=not _pgk,
                           help='需要側欄的 Polygon（Massive）Key，且方案含選擇權快照（Options Starter 以上）；每檔約 2～10 次查詢'):
                _tk = [str(x) for x in _fp['股票']] + [x.strip().upper() for x in (ss.get('factor_hold') or '').replace('，', ',').split(',') if x.strip()]
                _px = {str(r['股票']): float(r['股價']) for _, r in _fp.iterrows() if pd.notna(r.get('股價'))}
                with st.spinner(f'抓 {len(_tk)} 檔選擇權快照…'):
                    ss['_optrisk'] = optrisk_table(list(dict.fromkeys(_tk)), _pgk, _px)
                    ss['_optrisk_t'] = dt.datetime.now().strftime('%m/%d %H:%M')
            _oc2.caption('看每檔接下來 30 天市場預期的波動區間、大跌機率、偏斜。⚠️大波動＝30天後跌≥15% 的市場機率≥20%（常是財報或重大事件前）；'
                         '🐻選擇權偏空＝偏斜在這批裡最陡的 1/4。只提醒、不改選股（回測效果弱，t≈1.6～1.9）；換股時可把這幾檔延後或分批買。'
                         '機率是風險中性（市場定價），下跌機率通常偏高。' + ('' if _pgk else '　→ 側欄先填 Polygon（Massive）API Key'))
            if ss.get('_optrisk') is not None:
                st.caption(f"🧭 選擇權風險體檢（{ss.get('_optrisk_t')}）")
                st.dataframe(ss['_optrisk'], hide_index=True, use_container_width=True)
            # 2026-11-20 🔎 持股體檢
            _hold = st.text_input('🔎 持股體檢：輸入手上的美股代號（逗號分隔），看在這次全美股因子排名的位置', ss.get('factor_hold', ''), key='factor_hold_in',
                                  placeholder='例如 AEHR, BE, COHR, ARM, AXTI, UMC, HIMX')
            if _hold.strip():
                ss['factor_hold'] = _hold
                _hc = factor_holding_check(_dff, _hold.replace('，', ',').split(','))
                if _hc is not None:
                    if len(_dff) < 300:
                        st.warning(f'⚠️ 這次只分析 {len(_dff)} 檔，排名只在這些股票之間比；要用全美股A／B（約 1,000 檔以上）排名才有意義')
                    st.dataframe(_hc, hide_index=True, use_container_width=True)
                    st.caption('十年回測（大盤急跌、個股已跌≥50% 時）：因子排名前30% 之後120日平均 +59～+78%，中間40% 只有 +8～+11%，後30% +26～+30%（同期大盤 +17～+26%）。'
                               '前30% 續抱；其餘考慮換成上面的因子選股20檔，大跌當天不要換、分 2～3 次換。有融資先降槓桿。只是回測統計，不保證未來。')
            # 2026-12-05 📏 股價預估區間（20 個交易日）
            with st.container(border=True):
                st.markdown('**📏 股價預估區間（20 個交易日後）**：不是目標價，是「80% 機率落在這裡」的範圍')
                _pr_in = st.text_input('其他要估的股票（逗號分隔，需在這次分析的股票裡；空白＝因子選股＋持股體檢）', ss.get('prange_ids', ''), key='prange_in')
                ss['prange_ids'] = _pr_in
                _pr_ids = [x.strip().upper() for x in _pr_in.replace('，', ',').split(',') if x.strip()] or \
                    list(dict.fromkeys([str(x) for x in _fp['股票']] + [x.strip().upper() for x in (ss.get('factor_hold') or '').replace('，', ',').split(',') if x.strip()]))
                _ivm = {}
                if ss.get('_optrisk') is not None and '30天價平IV%' in ss['_optrisk'].columns:
                    _ivm = {str(a).upper(): float(b) for a, b in zip(ss['_optrisk']['股票'], ss['_optrisk']['30天價平IV%']) if pd.notna(b)}
                _prt = prange_table(_dff, _pr_ids, _ivm)
                if _prt is not None and len(_prt):
                    st.dataframe(_prt, hide_index=True, use_container_width=True)
                if _reg != '正常' or ((ss.get('_spy_tv') or {}).get('d200') or 0) < 0:
                    st.warning('⚠️ 大盤不在正常狀態：2008/09～2009/03 崩跌期，實際跌破「10%位置」的比例是 25%（正常 10%），下緣要再往下看')
                st.caption('做法：年化波動＝√[(Beta60×VIX)²＋特有波動²]（有跑🧭選擇權風險體檢就改用該檔選擇權價平 IV）；區間倍數用 2024/11～2026/10 美股 67.5 萬筆回測校準，'
                           '樣本外實際落在 10%～90% 之間 78.6%（目標 80%），用選擇權 IV 81.8%。因子分數只讓中心偏移 ≤0.5%／20日，遠小於波動，所以中位數≈現價：'
                           '因子選股的優勢是「一籃子平均多賺」，不是讓單一檔變好猜。用途：比較哪檔波動大、決定部位大小與停損距離（例如跌≥10%機率 30% 的股票少買一點）。'
                           '2009 反彈期跌破下緣只有 1%、2008 崩跌 25%：大盤狀態影響遠大於個股。')
            # 2026-12-06 📊 本月配置建議（組合B＋保險）
            with st.container(border=True):
                _amode = st.radio('配置方式', ['🧭 依局勢自動（建議）', '用 QQQ（固定組合B）', '不用 ETF（全部個股）'], key='alloc_mode2', horizontal=True)
                _noetf = _amode == '不用 ETF（全部個股）'
                if _amode.startswith('🧭'):
                    _ins_a, _ = alloc_insurance(ss.get('_spy_tv'))
                    _r60 = ss.get('_qqq_rel60')
                    _fp_cur, _ = factor_picks(_dff, regime=_reg, excl_weak=False, univ=FACTOR_UNIVS[0])
                    _fp_n1, _ = factor_picks(_dff, regime=_reg, excl_weak=False, univ=FACTOR_UNIVS[1])
                    _cap_a = st.number_input('總資金（美元，0＝只看比例）', min_value=0.0, value=float(ss.get('alloc_cap', 0.0)), step=1000.0, key='alloc_cap_auto')
                    ss['alloc_cap'] = _cap_a
                    _tv = ss.get('_spy_tv') or {}
                    _vx = pd.to_numeric(_dff['_vix'], errors='coerce').dropna() if '_vix' in _dff.columns else pd.Series(dtype=float)
                    _vx = float(_vx.median()) if len(_vx) else None
                    _calm = alloc_calm(_tv, _vx)
                    _cmode = st.radio('核心選股來源', ALLOC_CORE_OPTS, key='alloc_core_mode', horizontal=True,
                                      help='資金少（約 3 萬美元以下）又用有最低手續費的券商（例如複委託每筆最低 $15）時，S&P＋NDX 前5 交易筆數約少一半'
                                           '（每年約 70 筆對 150 筆）。回測報酬較高但最差段較差，且有成分股存活者偏差；用零佣金券商時手續費差異可忽略。')
                    _fp_sp = None
                    if _cmode != ALLOC_CORE_OPTS[0]:
                        _fp_sp, _ = factor_picks(_dff, regime=_reg, excl_weak=False, univ=FACTOR_UNIVS[2])
                        if _fp_sp is None or not len(_fp_sp):
                            st.warning('這次分析的股票裡找不到 S&P500／Nasdaq-100 成分股，改用全市場前10')
                    _stt, _apa = alloc_auto(_fp_cur, _fp_n1, _ins_a, _r60, _cap_a, calm=_calm, fp_sp=_fp_sp, core_mode=_cmode)
                    if _cmode != ALLOC_CORE_OPTS[0]:
                        st.caption('核心來源回測（十年 19 段，年化／最差回撤）：全市場前10 +24.3%／−31.4%；S&P＋NDX 前5 +33.7%／−28.9%；各半 +29.2%／−30.1%。'
                                   '新版 9 段：前5 平均 +28.7%（全市場前10 +18.8%），但最差段 −9.8%（全市場前10 +0.8%）。'
                                   '⚠️ 用現在的成分股回測，數字偏樂觀。「跌出前10才換」只少約 16 筆／年、年化少約 4.5 點，不建議。')
                    st.markdown({'空頭': '🔴 **空頭**：持股減半（50% 因子股＋50% 現金）',
                                 '科技領漲': '💻 **科技領漲**：60% 因子股（排除⚠️高風險）＋40% QQQ',
                                 '科技轉弱': '🟡 **科技轉弱**：100% 因子股（全市場），不買 QQQ'}[_stt]
                                + f"　｜　SPY 距 200 日線 {_tv.get('d200', float('nan')):+.1f}%、200 日線斜率 {_tv.get('slope200', float('nan')):+.2f}%；"
                                + (f"QQQ 近 60 日相對 SPY {_r60:+.1f}%" if isnum(_r60) else 'QQQ 資料抓取失敗（視為科技轉弱）'))
                    # 2026-12-09 恐慌提示（VIX≥30）：只提醒，不改配置
                    #   SPY 2007～2026：VIX≥30 且保險未啟動 → 20 日後上漲 69.1%、平均 +2.61%（全部日子 64.9%／+0.77%）；個股 2017～2026 勝率 70.7%、+5.9%
                    #   VIX≥30 且保險已啟動 → 63.6%／+1.32%，但 2008 只有 30%／−5.7%
                    #   回測「恐慌時取消保險」：2009～2025 各段 +1.4～+27pp，但 2008 崩盤 −32.6%→−49.3%（回撤 −18.8%→−31.7%）→ 保險規則不改
                    if isnum(_vx) and _vx >= 30:
                        if _ins_a:
                            st.warning(f"⚠️ 恐慌＋空頭：VIX {_vx:.1f} ≥30，保險已啟動 → **維持減半**。歷史上這時買進多半會賺（SPY 20 日後上漲 64%），"
                                       "但 2008 年只有 30%；取消保險在 2008 會從 −33% 變 −49%，所以不建議提前加碼。")
                        else:
                            st.success(f"🟢 恐慌加碼時機：VIX {_vx:.1f} ≥30，保險未啟動（200 日線仍往上）。歷史上 SPY 20 日後上漲 69%、平均 +2.6%"
                                       "（2020、2022、2025 年都是好買點）→ 照表持股、**不要恐慌賣出**；手上有閒置現金可以趁這時投入。")
                    if _calm:
                        st.warning(f"⚠️ 平靜過熱：SPY 高於 200 日線 {_tv.get('d200', 0):+.1f}%、VIX {_vx:.1f}（<16）。歷史上這種時候因子股優勢幾乎消失"
                                   "（之後 20 日平均 +0.3%，平時 +2.3%），可能出現動能失靈，預期報酬請調低；照常持有、不要因此換策略（回測顯示這時改用排除⚠️高風險並沒有比較好）。")
                    elif isnum(_vx):
                        st.caption(f"VIX {_vx:.1f}；平靜過熱門檻：SPY 高於 200 日線 ≥5% 且 VIX <16")
                    st.dataframe(_apa, hide_index=True, use_container_width=True)
                    st.caption('規則：SPY 在 200 日線下且 200 日線往下彎＝空頭；否則看 QQQ 近 60 日是否勝 SPY。'
                               '回測（全期約年化／平均回撤／最差回撤）：2017～2026 共 19 段 +25.6%／−8.6%／−24.9%（只買因子前10 +23.8%／−12.3%／−31.1%；固定組合B +21.4%／−9.5%／−25.8%）；'
                               '2021/12～2023/06 含 2022 空頭 +14.9%／−8.0%（固定組合B +3.7%／−11.8%）。狀態切法是看過資料後選的，屬樣本內，持續用新段落驗證。')
                else:
                    st.markdown('**📊 本月配置建議**：60% 因子前10檔＋40% ' + ('穩健動能10檔（低波動＋因子分數）' if _noetf else 'QQQ')
                                + '，大盤轉空才減半（2026-12-09 起不放飆股）' + ('放現金' if _noetf else ''))
                    _ins, _ins_txt = alloc_insurance(ss.get('_spy_tv'))
                    st.markdown(_ins_txt.replace(f'放 {ALLOC_SAFE_SYM}', '放現金') if _noetf else _ins_txt)
                    _cap = st.number_input('總資金（美元，0＝只看比例）', min_value=0.0, value=float(ss.get('alloc_cap', 0.0)), step=1000.0, key='alloc_cap_in')
                    ss['alloc_cap'] = _cap
                    _ap = alloc_plan(_fp, _dff, _ins, _cap, no_etf=_noetf)
                    st.dataframe(_ap, hide_index=True, use_container_width=True)
                    st.caption('回測（2024/11～2026/10，10 個起點平均）：只買因子前10 年化 +29.2%（起點不同 +9～+60%）、平均最大回撤 −32.5%；這個配置 +25.7%（+18～+40%）、−24.4%。'
                               '2008/09～2009/03 崩盤：因子前10 −58%、這個配置 −55%、加保險 −30%（回撤 −18%）；2009 反彈 +59%／+82%／+53%；2011 +16%／+29%／+24%。'
                               '保險在主要期間只觸發 3% 的時間，代價約每年少 3%。注意：QQQ 和因子選股都偏科技股；飆股組合是用 2023～2026 資料找的，可能高估。'
                               '飆股率是 F 組合的歷史「20 日漲 30% 以上」比例；飆股與核心重複時改選下一名。'
                               '不用 ETF 版（50因子10＋40穩健10＋10飆股）：2024/11～2026/10 年化 +17.8%、回撤 −24.6%（大型 AI 股領漲時落後 QQQ 版約 8%）；'
                               '2009 反彈 +64%、2011 +23%，都比只買因子10好；2008 加保險回撤 −18%。')
            if st.button(f'📥 這 {len(_fp)} 檔存成「因子選股20」清單（覆蓋）', key='factor_to_list'):
                ss['lists']['因子選股20'] = [str(x) for x in _fp['股票']]
                save_custom_lists(ss['lists'])
                st.success(f"✅ 已存成「因子選股20」（{len(_fp)} 檔）；下個月再跑一次全美股分析、重新存就是換股")

    _pm, _ps = monthly_picks(df)
    if _pm is not None:
        with st.expander(f'📦 本月建議組合（主力 {len(_pm)} 檔／保守 {len(_ps)} 檔；每10個交易日檢查、還在清單就續抱、等權重）', expanded=False):
            st.caption('依美股三年投資組合模擬（三組樣本、每20個交易日換股、扣0.2%成本）：主力＝命中 S 或 W、排除⚠️毛利率年減／近20日平淡／中期弱勢（12-1月輸大盤≥20%），依多方力道取前20檔'
                       '（2026-11-06 三樣本重算：年化約 25～31%（S&P 500 同期約19%）、最大回撤約 −19～−28%；加排除中期弱勢後三個樣本年化都提高 1.6～6 個百分點、回撤也變小）；保守＝營運雙優（毛利率年增≥2pp＋EPS大幅優於預期≥10%），'
                       '新股票驗證夏普最高、回撤接近大盤（需勾「💎 財報品質」）。'
                       '**換股：每10個交易日檢查，還在本月建議清單（不必前20）就續抱、掉出清單才賣**（2026-11-08 回測比每20日全換年化多約 +5～+15 個百分點；只買10檔回撤變深、不建議）；**不設固定停損**（2026-11-04 三年回測：停損−8% 年化約砍半、夏普全部變差；空頭時訊號常先洗再漲）；'
                       '要控制風險請用大盤指引的建議持股調整總資金。S9／彩券型怕大回撤可改用「移動停利10%」（自進場後最高收盤回落10%出場，S9 回撤 −32%→−20%，年化少約11個百分點）。只有三年樣本，僅供參考。')
            _cols = [c for c in ('精選', '🎯高勝率', '⚠️高回撤', 'S+W命中數', '股票', '名稱', '類股', '股價', '多方力道', '選股型命中', '回測高勝率命中', '組合型態', '大盤適用', '財報訊號') if c in df.columns]
            _a, _b = st.columns(2)
            _a.markdown('**🚀 主力組合**（S 或 W，排除⚠️毛利率年減／平淡／中期弱勢）' + ('　⭐精選5：' + '、'.join(f"{r['股票']}" for _, r in _pm[_pm['精選'] == '⭐'].iterrows()) if (_pm['精選'] == '⭐').any() else ('　⭐精選5：大盤跌破60日線，不集中，20檔等權' if len(_pm) else '')))
            _a.caption('⚠️高回撤＝命中 S6（高特有波動＋EPS大幅優於預期＋漲時量≥跌時量）／W21（多方力道≥80＋向上跳空＋短線過熱）／W36（多方力道≥80＋EPS優於預期＋短線過熱）：20日內平均最大回撤約 −12～−13%（全體 −7.6%），報酬 +3～5%，買了要能忍震盪，不必排除')
            _a.caption('⭐精選5＝主力20檔裡命中 S／W 組合數最多的5檔（同數選60日波動低）；只在大盤站上60日線時標，跌破就回到20檔等權。回測（美股三組＋台股上櫃三年）多頭年化多 +13～+58 個百分點、回撤深 6～16 點；空頭時集中5檔反而虧更多（台股上櫃 2022 −16% 對 20檔 +4%），所以跌破60日線不標')
            _a.dataframe(_pm[_cols], hide_index=True, use_container_width=True)
            _b.markdown('**🛡️ 保守組合**（營運雙優）' + ('' if len(_ps) else '　— 沒有符合的股票，或沒勾「💎 財報品質＋P/E位階」'))
            if len(_ps):
                _b.dataframe(_ps[_cols], hide_index=True, use_container_width=True)
            _sh = df[df['🎯高勝率'] != ''] if '🎯高勝率' in df.columns else df.iloc[:0]
            st.markdown('**🎯 高勝率穩定**（每個回測樣本20日勝率都>60%的組合，只標示、不改本月建議）：' + ('　'.join(f"{r['股票']} {r['名稱']}（{r['🎯高勝率'][1:]}）" for _, r in _sh.sort_values('多方力道', ascending=False).iterrows()) if len(_sh) else '目前沒有股票命中'))
            st.caption('　'.join(f'{nm}：{"＋".join(c)}（{d}）' for nm, c, d in STABLE_WIN_COMBOS))
            _meta = load_pick_meta()
            _trk = pick_tracker(results, _meta)
            _pt = pick_tracker_text(_trk)
            if _pt:
                st.markdown(_pt)
            # 2026-11-08 兩週換股檢查：還在清單就續抱、掉出清單才賣
            _elig = [str(x) for x in monthly_picks(df, 10 ** 6)[0]['股票']]
            _anz = {str(r['stockId']) for r in results} | {str(p['stockId']) for p in (B.get('pool') or [])}
            _rb = pick_rebalance(_meta, _elig, _anz)
            if _rb:
                _nmap = {str(r['stockId']): r.get('name', '') for r in results}
                st.markdown(pick_rebalance_text(_rb, _trk['days'] if _trk else None, _nmap))
                if (_rb['sell'] or _rb['buy']) and st.button(f"🔄 套用換股：賣 {len(_rb['sell'])} 檔、補 {len(_rb['buy'])} 檔 → 更新「我的清單4」（報酬監控從今天重新起算）", key='pick_rebal'):
                    ss['lists']['我的清單4'] = _rb['new']
                    save_custom_lists(ss['lists'])
                    _d0 = max((r['bars'].date[-1] for r in results if r.get('bars') is not None), default=str(dt.date.today()))
                    save_pick_meta(dict(date=_d0, ids=_rb['new']))
                    st.success(f"✅ 已更新「我的清單4」（{len(_rb['new'])} 檔），以 {_d0} 收盤重新起算報酬")
            if st.button(f'📥 主力組合 {len(_pm)} 檔存成「我的清單4」（覆蓋，並從今天開始監控組合報酬）', key='pick_to_list4', disabled=not len(_pm)):
                ss['lists']['我的清單4'] = [str(x) for x in _pm['股票']]
                save_custom_lists(ss['lists'])
                _d0 = max((r['bars'].date[-1] for r in results if r.get('bars') is not None), default=str(dt.date.today()))
                save_pick_meta(dict(date=_d0, ids=[str(x) for x in _pm['股票']]))
                st.success(f'✅ 已存成「我的清單4」（{len(_pm)} 檔），以 {_d0} 收盤為進場價開始監控報酬')
            # 2026-11-06 分批累加：每批把「全部候選股」累加到清單4，最後跑一次清單4 選出全市場前20檔
            _allc = df[df['_sw'] & ~df['_warn']]
            _cur = ss['lists'].get('我的清單4', [])
            _ca, _cb = st.columns(2)
            if _ca.button(f'➕ 這批全部候選 {len(_allc)} 檔累加到「我的清單4」（目前 {len(_cur)} 檔）', key='pick_acc4', disabled=not len(_allc),
                          help='分批跑全市場時用：每批都按一次，最後載入「我的清單4」再跑一次批次分析，選出全市場前20檔'):
                _new = list(dict.fromkeys(list(_cur) + [str(x) for x in _allc['股票']]))
                ss['lists']['我的清單4'] = _new
                save_custom_lists(ss['lists'])
                st.success(f'✅ 已累加：「我的清單4」共 {len(_new)} 檔（新增 {len(_new) - len(_cur)} 檔）')
            if _cb.button('🗑️ 清空「我的清單4」（每月開始累積前按一次）', key='pick_clr4'):
                ss['lists']['我的清單4'] = []
                save_custom_lists(ss['lists'])
                st.success('✅ 已清空「我的清單4」')
    _tl = top_mark_lines(df)
    st.caption('名稱欄註記＝命中「四大前30組合」：' + '　'.join(f'{e}{n}＝{d}前30組' for _, e, n, d in TOP30_LABELS) + '（數字＝命中幾組；⚠️回撤 跟 💰／🚀 沒有重疊，回撤深的組合報酬並不高）')
    if _tl:
        st.info('\n\n'.join(_tl) + '\n\n（摘要表「🏅標示」欄同步標出；勝率／飆股率取命中組合中最高的一個，只用三年回測驗證過的 S／W／F 清單）')
    c1, c2, c3, c5, c4 = st.columns([1.2, 1.4, 1.4, 1.1, 1])
    f_rg = c5.radio('大盤適用', ['全部', '有✅', '不含❌'], horizontal=True,
                    help='依今日大盤狀態，看命中的組合在這種大盤下的回測：有✅＝至少一個組合有效；不含❌＝排除命中「這種大盤下回測為負」組合的股票')
    f_pb = c1.radio('進場條件', ['全部', '✅ 符合進場', '❌ 不符合'], horizontal=True)
    f_sc = c2.radio('評分', ['全部', '80+', '65-79', '50-64', '<50'], horizontal=True)
    f_pt = c3.radio('型態確認', ['全部', '✅ 已突破', '🔥 剛突破', '🕒 成形中', '－ 無'], horizontal=True)
    kw = c4.text_input('搜尋代號/名稱')
    m = pd.Series(True, index=df.index)
    if f_pb != '全部':
        m &= df['_pbPass'] == (f_pb == '✅ 符合進場')
    sc = df['多方力道']
    m &= {'全部': True, '80+': sc >= 80, '65-79': (sc >= 65) & (sc < 80), '50-64': (sc >= 50) & (sc < 65),
          '<50': sc < 50}[f_sc]
    ptm = {'全部': None, '✅ 已突破': ['breakout', 'justbreak'], '🔥 剛突破': ['justbreak'],
           '🕒 成形中': ['forming'], '－ 無': ['none']}[f_pt]
    if ptm:
        m &= df['_pt'].isin(ptm)
    if kw:
        m &= df['股票'].str.contains(kw) | df['名稱'].str.contains(kw)
    if f_rg == '有✅' and '_regOk' in df.columns:
        m &= df['_regOk'] > 0
    elif f_rg == '不含❌' and '_regBad' in df.columns:
        m &= df['_regBad'] == 0
    view = df[m].drop(columns=['_pbPass', '_pt', '_regOk', '_regBad', '_winBy', '_moonBy', '_sw', '_warn', '_dual'], errors='ignore')
    st.caption(f'顯示 {len(view)} / {len(df)} 檔（點欄位標題可排序）')
    colcfg = {c: st.column_config.NumberColumn(format='%.1f') for c in
              ['+DI', '-DI', 'ADX', 'ADXR', '布林位置%', '布林寬度%', 'RS(vs SPY)%', 'P/E', '目標價上檔空間%', '營收YoY%(最新季)',
               '營收QoQ%(最新季)', '均價YoY%(最新季)', 'YoY乖離度(近3季合計)pp'] if c in view.columns}
    colcfg['量比'] = st.column_config.NumberColumn(format='%.2f')
    colcfg['漲跌幅%'] = st.column_config.NumberColumn(format='%.2f')
    colcfg['股價'] = st.column_config.NumberColumn(format='%.2f')
    colcfg['成交量'] = st.column_config.NumberColumn(format='%d')
    # 命中欄分色：選股型S＝綠、指定組合#/M＝紫、回測高勝率W＝青、回測飆股F＝粉紅
    hit_colors = {'選股型命中': '#00a050', '指定組合命中': '#7c3aed', '回測高勝率命中': '#0097a7', '回測飆股命中': '#d81b60'}
    try:
        sty = view.style
        for c, colr in hit_colors.items():
            if c in view.columns:
                sty = sty.set_properties(subset=[c], **{'color': colr, 'font-weight': '600'})
        if '財報日' in view.columns:
            # 7天內要公布財報：橘紅色提醒（財報前後波動大）
            def _earn_css(v):
                m_ = re.search(r'（(\d+)天）', str(v))
                n_ = 0 if '（今天）' in str(v) else (1 if '（明天）' in str(v) else (int(m_.group(1)) if m_ else None))
                return 'color:#e65100;font-weight:700' if n_ is not None and n_ <= 7 else ''
            sty = sty.map(_earn_css, subset=['財報日']) if hasattr(sty, 'map') else sty.applymap(_earn_css, subset=['財報日'])
        if '組合型態' in view.columns:
            _sc = {'進攻': 'color:#d84315;font-weight:700', '穩健': 'color:#2e7d32;font-weight:700', '彩券': 'color:#8e24aa;font-weight:700'}
            def _style_css(v):
                return next((c for k, c in _sc.items() if k in str(v)), '')
            sty = sty.map(_style_css, subset=['組合型態']) if hasattr(sty, 'map') else sty.applymap(_style_css, subset=['組合型態'])
        show_obj = sty
    except Exception:  # noqa  沒有 jinja2 等套件時退回不上色
        show_obj = view
    st.dataframe(show_obj, hide_index=True, use_container_width=True, column_config=colcfg,
                 height=min(560, 38 + 35 * max(len(view), 1)))
    b1, b2, b3 = st.columns([1, 1.4, 2])
    b1.download_button('📥 匯出 Excel', df_to_excel_bytes(view, '批次分析摘要'),
                       file_name=f'美股批次分析摘要_{dt.date.today()}.xlsx')
    recs = hit_records(results, K, live)
    b2.download_button(f'🎯 匯出命中組合股票（{len(recs)}檔）', hits_excel_bytes(recs),
                       file_name=f'美股命中組合股票_{dt.date.today()}.xlsx', disabled=not recs, key='dl_hits')
    if b3.button('📌 將命中股票加入追蹤紀錄', disabled=not recs, key='add_track'):
        n = append_hit_log(recs)
        st.success(f'已加入 {n} 筆新紀錄（同一天同一檔不重複）')

    st.divider()
    opts = [f"{r['stockId']} {r['name']}（{r['total']}分）" for r in results]
    pick = st.selectbox('🏷️ 個股詳細分析', range(len(results)), format_func=lambda i: opts[i])
    render_single(st, ss, results[pick], vpp)


def _tags(sigs):
    return ''.join(f"<span class='tagb {t}'>{'▲' if t == 'bull' else '▼' if t == 'bear' else '─'} {s}</span>" for s, t in sigs)


def render_analyst(st, d):
    c = d.get('consensus')
    if c:
        n = sum(int(c.get(k) or 0) for k in ('strongBuy', 'buy', 'hold', 'sell', 'strongSell'))
        st.markdown('##### 🏦 分析師評等總覽')
        st.markdown(f"🟢 強力買進 {c.get('strongBuy', 0)}　🟢 買進 {c.get('buy', 0)}　🟡 持有 {c.get('hold', 0)}　"
                    f"🔴 賣出 {c.get('sell', 0)}　🔴 強力賣出 {c.get('strongSell', 0)}　（共 {n} 位分析師）")
    g = d.get('grades') or []
    if g:
        st.markdown('##### 🔔 最近評等異動')
        st.dataframe(pd.DataFrame([{'日期': x.get('date'), '機構': x.get('gradingCompany'), '原評等': x.get('previousGrade'),
                                    '新評等': x.get('newGrade'), '動作': x.get('action')} for x in g[:8]]),
                     hide_index=True, use_container_width=True)
    pc_, ps_ = d.get('pt_consensus'), d.get('pt_summary')
    if pc_ or ps_:
        st.markdown('##### 🎯 分析師目標價')
        txt = []
        if pc_:
            txt.append(f"共識目標價 **${fnum(pc_.get('targetConsensus'), 2) if isnum(pc_.get('targetConsensus')) else '--'}**　"
                       f"區間 ${pc_.get('targetLow', '--')} ~ ${pc_.get('targetHigh', '--')}")
        if ps_:
            try:
                q, y = float(ps_.get('lastQuarterAvgPriceTarget')), float(ps_.get('lastYearAvgPriceTarget'))
                txt.append(f"近一季平均目標價 vs 去年：{(q - y) / y * 100:+.1f}%（${y:.2f} → ${q:.2f}）")
            except Exception:  # noqa
                pass
        st.markdown('　｜　'.join(txt))
    ins = d.get('insider') or []
    if ins:
        st.markdown('##### 👤 最近內部人交易')
        st.dataframe(pd.DataFrame([{'日期': x.get('transactionDate') or x.get('filingDate'), '姓名': x.get('reportingName'),
                                    '職稱': x.get('typeOfOwner'), '類型': x.get('transactionType'),
                                    '股數': x.get('securitiesTransacted'), '價格': x.get('price')} for x in ins[:8]]),
                     hide_index=True, use_container_width=True)
    if not (c or g or pc_ or ps_ or ins):
        st.caption('目前查無分析師評等／目標價／內部人交易資料（可能沒有分析師覆蓋，或 FMP 無該類資料）。')
    st.caption('ⓘ FMP 目前不提供空單比例（short interest）資料，故無此項。')
    if d.get('errs'):
        st.warning('部分資料讀取失敗：' + '　'.join(d['errs']))


def render_single(st, ss, r, vpp):
    b, info = r['bars'], r['info']
    e = b.n - 1
    dm, pb, pt, sig = info['dm'], info['pb'], info['pt'], info['sig']
    total = r['total']
    last_c = b.close[e]
    prev_c = b.close[e - 1] if e >= 1 else last_c
    chg = last_c - prev_c
    chgp = chg / prev_c * 100 if prev_c else 0
    vr = b.volume[e] / b.vm20[e] if b.vm20[e] else 1
    st.subheader(f"🏷️ {r['stockId']} {r['name']}")
    m1, m2, m3, m4 = st.columns(4)
    m1.metric('最新收盤', '$' + fnum(last_c, 2), f'{chg:+.2f} ({chgp:+.2f}%)', delta_color='inverse')
    m2.metric('當日成交量', f'{b.volume[e]:,.0f}')
    m3.metric('量比 vs MA20', f"{vr:.2f}x（{'放量' if vr > 1.2 else '縮量' if vr < 0.8 else '正常'}）")
    m4.metric('資料日期', b.date[e])

    st.markdown('#### 📊 多方力道評分')
    cA, cB = st.columns([1, 2])
    lbl = '強力買進訊號' if total >= 80 else '可考慮進場' if total >= 65 else '觀望為主' if total >= 50 else '不建議進場'
    col = '#00c864' if total >= 80 else '#2196f3' if total >= 65 else '#f0a500' if total >= 50 else '#ff3c3c'
    cA.markdown(f"<div style='font-size:56px;font-weight:700;color:{col};line-height:1'>{total}</div>"
                f"<div class='small'>綜合評分 / 100</div><div style='color:{col};font-weight:700'>{lbl}</div>",
                unsafe_allow_html=True)
    for t, s, mx, d in [('🧭 方向性 (+DI vs -DI)', dm['diPts'], 50, '+DI相對-DI的優勢程度'),
                        ('💪 趨勢強度 (ADX)', dm['adxPts'], 30, 'ADX值，越高趨勢越明確'),
                        ('🚀 趨勢動能 (ADX vs ADXR)', dm['adxrPts'], 20, 'ADX>ADXR代表趨勢正在轉強')]:
        cB.progress(min(1.0, s / mx), text=f'{t}　{s:.1f}/{mx}　（{d}）')
    st.markdown('#### 🔔 技術訊號')
    st.markdown(_tags(dm['sigs']), unsafe_allow_html=True)

    st.markdown('#### 💡 操作建議')
    ma20v = b.ma20[e] or last_c
    bbUp = b.bbU[e] or last_c * 1.1
    name = f"{r['stockId']} {r['name']}"
    if total >= 80:
        act = '🟢 積極做多'
        adv = [f'**{name}** 多方力道評分 {total} 分，DMI顯示多方力道強勁，建議積極做多。']
        if dm['tdir'] == '多頭':
            adv.append('+DI大於-DI且趨勢轉強，順勢操作，逢低分批佈局。')
        sl, tg = f'停損設於 **${ma20v * 0.97:.2f}**（20MA下方3%）', f'目標參考 **${bbUp:.2f}**（布林上軌）'
    elif total >= 65:
        act = '🔵 可考慮進場'
        adv = [f'**{name}** 評分 {total} 分，DMI偏多，可考慮分批進場。', '建議等待回測均線後再進場，降低風險。']
        sl, tg = f'停損建議 **${ma20v * 0.98:.2f}**（20MA下方2%）', f'短線目標 **${last_c * 1.08:.2f}**（+8%）'
    elif total >= 50:
        act = '🟡 觀望為主'
        adv = [f'**{name}** 評分 {total} 分，DMI訊號混雜或趨勢不明確，建議觀望。', '等待ADX轉強或+DI/-DI方向明確後再行動。']
        sl, tg = '暫不建議進場', '等待更佳時機'
    else:
        act = '🔴 不適合進場'
        adv = [f'**{name}** 評分 {total} 分，DMI偏空，不建議進場。',
               '目前-DI大於+DI，空方力道較強，切忌逆勢做多，等待趨勢反轉。' if dm['tdir'] == '空頭' else 'DMI指標偏弱或資料不足，應持現金等待機會。']
        sl, tg = '持倉者建議設停損出場', '等待多頭訊號出現'
    hints = [s[0] for s in dm['sigs'] if s[1] == 'bull'][:5]
    import re as _re

    def _b(t):
        return _re.sub(r'\*\*(.+?)\*\*', r'<b>\1</b>', t)
    html = (f"<div style='background:rgba(33,150,243,.08);border:1px solid rgba(33,150,243,.3);border-radius:10px;"
            f"padding:12px 18px;line-height:1.9'><div style='font-size:17px;font-weight:700'>{act}</div>"
            + '<br>'.join(_b(a) for a in adv)
            + f"<div style='margin-top:6px'>🛑 <b>停損：</b>{_b(sl)}<br>🎯 <b>目標：</b>{_b(tg)}"
            + (f"<br>✅ <b>多頭訊號：</b>{' · '.join(hints)}" if hints else '') + '</div></div>')
    st.markdown(html, unsafe_allow_html=True)

    akey = r['stockId'] + b.date[e]
    if st.button('🤖 AI 智能綜合分析', key='ai_' + akey):
        k = ss.get('openai_key', '').strip()
        if not k:
            ss['ai'][akey] = '請先在左側輸入 OpenAI API Key，才能使用 AI 智能綜合分析。'
        else:
            with st.spinner('正在請 AI 綜合研判技術面數據，請稍候…'):
                try:
                    ss['ai'][akey] = run_ai(build_ai_prompt(r), k, ss.get('openai_model', 'gpt-4o-mini'))
                except Exception as ex:  # noqa
                    ss['ai'][akey] = f'❌ AI 分析失敗：{ex}\n請確認 API Key 是否正確、額度是否足夠，或稍後再試。'
    if akey in ss['ai']:
        st.markdown(ss['ai'][akey])

    fkey = 'fund_' + r['stockId']
    if st.button('🏦 載入分析師評等／目標價／內部人交易', key='btn_' + fkey):
        tok = ss.get('token', '').strip()
        if not tok:
            st.error('請先在左側輸入 FMP API Key。')
        else:
            with st.spinner('正在抓取分析師評等、目標價與內部人交易資料…'):
                ss[fkey] = fetch_analyst_bundle(r['stockId'], tok)
    if ss.get(fkey):
        render_analyst(st, ss[fkey])

    cL, cR = st.columns(2)
    with cL:
        st.markdown('#### 🎯 回後買上漲 · 進場條件核對')
        if pb['allPass']:
            st.success('✅ 符合進場條件（必要條件全部通過）' + ('  +成交量增加分' if pb['bonusPassed'] else ''))
        else:
            st.error(f"❌ 不符合進場條件（必要條件 {pb['requiredPassed']}/{pb['requiredTotal']} 通過）")
        for x in pb['results']:
            icon = '✅' if x['pass_'] else ('❌' if x['required'] else '—')
            st.markdown(f"{icon} {x['label']}" + ('' if x['required'] else '（加分）')
                        + (f"　<span class='small'>({x['detail']})</span>" if x['detail'] else ''), unsafe_allow_html=True)
    with cR:
        st.markdown('#### 🔍 型態確認（15種進場型態）')
        if pt['anyJustBroke']:
            st.warning('🔥 偵測到剛突破買點（較前一交易日新增）')
        elif pt['anyBreakout']:
            st.success('✅ 偵測到型態突破買點')
        elif pt['anyFormed']:
            st.info('🕒 型態成形中，尚未突破確認')
        else:
            st.caption('－ 目前未偵測到符合的進場型態')
        hc_hit = [x['name'] for x in pt['results'] if x['id'] in HIGH_CONSOLIDATION_PATTERNS and x['formed']]
        if hc_hit:
            st.info('📈 高檔強勢整理：' + '、'.join(hc_hit) + '（回測顯示強勢股出現多為洗盤後續漲，留意是否守住首日低點）')
        for x in pt['results']:
            icon = '🔥' if x['justBroke'] else ('✅' if x['breakout'] else ('🕒' if x['formed'] else '－'))
            st.markdown(f"{icon} **{x['name']}**" + ('（高檔強勢整理）' if x['id'] in HIGH_CONSOLIDATION_PATTERNS else '')
                        + f"<br><span class='small'>{x['desc']}" + (f"<br>{x['detail']}" if x['formed'] else '') + '</span>',
                        unsafe_allow_html=True)

    st.markdown('#### 📐 指標對照')
    g1, g2, g3, g4, g5 = st.columns(5)
    rv = b.rsi[e]
    g1.metric('RSI', fnum(rv))
    g1.caption('⚠️ 超買區（>70）' if (rv or 0) > 70 else '💚 超賣區（<30）' if (rv or 100) < 30 else '正常區間（30-70）')
    if b.kdK[e] is not None:
        g2.metric('KD', f"K={b.kdK[e]:.1f} D={b.kdD[e]:.1f}")
        g2.caption('K>D 偏多' if b.kdK[e] > b.kdD[e] else 'K<D 偏空')
    cross = ''
    if e >= 1:
        if b.macd[e - 1] <= b.macdSig[e - 1] and b.macd[e] > b.macdSig[e]:
            cross = '⚡黃金交叉'
        elif b.macd[e - 1] >= b.macdSig[e - 1] and b.macd[e] < b.macdSig[e]:
            cross = '⚡死亡交叉'
    g3.metric('MACD', f"DIF={b.macd[e]:.2f}")
    g3.caption(f"Signal={b.macdSig[e]:.2f}　柱={b.macdHist[e]:.2f}　"
               + ('DIF在Signal上方，偏多' if b.macd[e] > b.macdSig[e] else 'DIF在Signal下方，偏空') + (' ' + cross if cross else ''))
    if sig['bbPos'] is not None:
        bw = (b.bbU[e] - b.bbL[e]) / last_c * 100
        g4.metric('布林位置', f"{sig['bbPos']:.0f}%")
        g4.caption(f'上軌 {b.bbU[e]:.2f}　下軌 {b.bbL[e]:.2f}　寬度 {bw:.1f}%' + ('　🔸收窄，留意變盤' if bw < 8 else ''))
    prof, vps = info['prof'], info['vps']
    if prof:
        g5.metric('分價量表 POC', f"{prof['pocPrice']:.1f}")
        g5.caption(f"POC區 {prof['pocLow']:.1f}~{prof['pocHigh']:.1f}　"
                   + (vps['detail'].split('：')[0] if vps['detail'] else '無訊號'))
    ma_rows = [{'均線': nm, '數值': round(arr[e], 2), '股價偏離%': round((last_c - arr[e]) / arr[e] * 100, 2)}
               for nm, arr in (('MA5', b.ma5), ('MA10', b.ma10), ('MA20', b.ma20), ('MA60', b.ma60)) if arr[e] is not None]
    if vps['detail']:
        st.caption('分價量表訊號：' + vps['detail'])
    st.dataframe(pd.DataFrame(ma_rows), hide_index=True)

    st.markdown('#### 📉 技術分析圖表')
    st.plotly_chart(draw_chart(r, vpp), use_container_width=True, theme=None)
    with st.expander('📋 原始資料（最近20筆）'):
        s = max(0, e - 19)
        raw = pd.DataFrame({'日期': b.date[s:], '開盤': b.open[s:], '最高': b.high[s:], '最低': b.low[s:],
                            '收盤': b.close[s:], '成交量': b.volume[s:], 'MA5': b.ma5[s:], 'MA20': b.ma20[s:],
                            'MA60': b.ma60[s:], 'RSI': b.rsi[s:], 'KD-K': b.kdK[s:], 'KD-D': b.kdD[s:],
                            'MACD': b.macd[s:], 'Signal': b.macdSig[s:], 'BB上軌': b.bbU[s:], 'BB下軌': b.bbL[s:]})
        st.dataframe(raw.iloc[::-1].round(2), hide_index=True, use_container_width=True)



# ────────────────────────────────────────────────────────────────────
def render_tracking(st, ss, K):
    log = load_hit_log()
    st.subheader('📈 命中組合每日追蹤')
    st.caption(f'追蹤紀錄檔：{HIT_LOG_FILE}　｜　每次批次分析自動累加（可在側邊欄關閉），同一天同一檔只記一次。'
               '進場價＝命中當天收盤價；「5/10/20日報酬」要等滿天數才會出現。')
    if not len(log):
        st.info('目前沒有追蹤紀錄。跑一次批次分析（建議用「漲幅前100／成交量前100」），命中組合的股票會自動加入。')
        return
    c1, c2, c3, c4 = st.columns([1.2, 1.2, 1.2, 1])
    c1.metric('追蹤紀錄', f'{len(log)} 筆')
    c2.metric('股票數', f"{log['股票代號'].nunique()} 檔")
    c3.metric('期間', f"{log['日期'].min()} ~ {log['日期'].max()}")
    if c4.button('🔄 更新追蹤報酬', type='primary', key='upd_track'):
        tok = ss.get('token', '').strip()
        if not tok:
            st.error('請先輸入 FMP API Key')
        else:
            prog = st.progress(0.0, text='抓取最新股價中...')
            ss['track_perf'] = track_performance(log, tok, delay=0.0,
                                                 progress=lambda i, n: prog.progress(i / n, text=f'抓取最新股價：{i}/{n}'))
            prog.empty()
    perf = ss.get('track_perf')
    days = sorted(log['日期'].unique(), reverse=True)
    pick = st.selectbox('檢視日期', ['全部'] + days, key='track_day')
    if perf is None or not len(perf):
        view = log if pick == '全部' else log[log['日期'] == pick]
        st.caption('尚未更新報酬，先顯示原始命中紀錄。按「🔄 更新追蹤報酬」抓最新股價。')
        st.dataframe(view.drop(columns=['命中組合']), hide_index=True, use_container_width=True)
    else:
        view = perf if pick == '全部' else perf[perf['日期'] == pick]
        st.markdown('##### 🧾 追蹤明細')
        st.dataframe(view, hide_index=True, use_container_width=True, height=380)
        st.markdown('##### 🧩 組合實盤表現（命中後實際報酬 vs 回測記錄）')
        ex_intra = st.checkbox('組合彙總排除盤中命中（舊紀錄：含「地量」的命中視為疑似盤中假訊號）', True, key='track_ex_intra',
                               help='2026-10-19 以前，盤中加入追蹤時成交量沒換算成全天量，很多股票被誤判成「地量」；排除後的組合表現較接近實際')
        perf_s = perf[~perf.apply(lambda r: is_intraday_hit(r.to_dict()), axis=1)] if ex_intra else perf
        summ = combo_track_summary(perf_s, K)
        if ex_intra:
            st.caption(f'已排除 {len(perf) - len(perf_s)} 筆盤中／疑似盤中假訊號命中（追蹤明細仍全部顯示）')
        st.caption('實盤勝率明顯低於回測記錄的組合，代表可能是過度適配，可考慮從指定組合移除；樣本少於10筆前先別下結論。')
        st.dataframe(summ, hide_index=True, use_container_width=True, height=380)
        st.download_button('📥 匯出追蹤報表', sheets_to_xlsx([('命中紀錄', log), ('追蹤明細', perf), ('組合彙總', summ)]), file_name=f'美股命中追蹤_{dt.date.today()}.xlsx', key='dl_track')
    with st.expander('🗂️ 管理追蹤紀錄'):
        keep_days = st.number_input('只保留最近幾天的紀錄', 5, 3650, 120, 5, key='keep_days')
        if st.button('🧹 刪除更早的紀錄', key='prune_track'):
            cut = str(dt.date.today() - dt.timedelta(days=int(keep_days)))
            log2 = log[log['日期'] >= cut]
            log2.to_csv(HIT_LOG_FILE, index=False, encoding='utf-8-sig')
            ss['track_perf'] = None
            st.success(f'已刪除 {len(log) - len(log2)} 筆')
        st.code(DAILY_USAGE, language='text')

# ────────────────────────────────────────────────────────────────────
# ════════════════════════════════════════════════════════════════════
# 2026-12-07 🧺 操作模式回測：用回測原始紀錄模擬「每20個交易日換股」的持股組合（含只買5檔）
#   10 個不同起始日各跑一次取平均（起點運氣影響很大，所以列出範圍）；每期扣 0.2% 交易成本；未截尾報酬
#   因子分數＝半年動能 rs6_1 與低應計比率 accr 的百分位平均；系統規則：排追高組合、F≥6（有資料時）、同類股上限
#   穩健＝特有波動最低 30% 的股票裡依因子分數挑；飆股＝命中 F 組合中歷史飆股率最高者，+30% 停利（有 xTp30 用精確值）
#   保險（要抓 SPY）：SPY 在 200 日線下且 200 日線 20 天內往下彎 → 全部減半放現金（年化 4%）
#   離線回測（2024/11～2026/10）：因子前10 +29.2%／平均回撤 −32.5%；因子前5每類1檔 +8.9%／−39.4%；混合5 +3.0%／−34.5%（5 檔都比 10 檔差）
# ════════════════════════════════════════════════════════════════════
OPM_STEP, OPM_COST, OPM_CASH = 20, 0.2, 0.32


def _opm_prep(df, K):
    d = df.dropna(subset=['ret20d']).reset_index(drop=True)   # 多段資料合併後索引會重複，挑股用 .loc 會錯
    for c_ in ('rs6_1', 'accr', 'fscore', 'ivol60', 'mfu20'):
        if c_ not in d.columns:
            d[c_] = np.nan
    if 'sector' not in d.columns:
        d['sector'] = ''
    d['sector'] = d['sector'].fillna('').astype(str)
    g = d.groupby('evalDate')
    d['_f'] = (g['rs6_1'].rank(pct=True) + (-d['accr']).groupby(d['evalDate']).rank(pct=True).fillna(0.5)) / 2
    d['_vq'] = g['ivol60'].rank(pct=True)
    fl = build_condition_flags(d)
    fl = {k: np.asarray(pd.Series(v).fillna(False).astype(bool)) for k, v in fl.items()}
    n = len(d)
    ch = np.zeros(n, bool)
    for cb in FACTOR_CHASE_COMBOS:
        if all(x in fl for x in cb):
            ch |= np.logical_and.reduce([fl[x] for x in cb])
    d['_chase'] = ch
    hot = K.get('BT_HOT_COMBOS', []) if isinstance(K, dict) else []
    best = np.full(n, np.nan)
    for cb in hot:
        if not all(x in fl for x in cb):
            continue
        try:
            r = _stat20(combo_stats(cb, 'F', K).get('moon'))
        except Exception:  # noqa
            r = None
        if not isnum(r):
            continue
        m = np.logical_and.reduce([fl[x] for x in cb])
        best = np.where(m & ~(best >= r), r, best)
    d['_moon'] = best
    # 飆股出場：+30% 停利（新版回測有逐日判斷的 xTp30／xSt15Tp30，舊資料用 20 日最高漲幅近似）
    if 'xTp30' in d.columns and d['xTp30'].notna().mean() > 0.5:
        d['_tp30'] = d['xTp30']
    else:
        d['_tp30'] = np.where(d['mfu20'] >= 30, 30.0, d['ret20d'])
    d['_tp30sl15'] = d['xSt15Tp30'] if 'xSt15Tp30' in d.columns and d['xSt15Tp30'].notna().mean() > 0.5 else np.nan
    _w = np.zeros(len(d), bool)   # 2026-12-08 近高點／低Beta／平淡
    for c_, f_ in (('high52Dist', lambda v: v >= -5), ('beta60', lambda v: v < 0.8), ('max1d20', lambda v: v < 3)):
        if c_ in d.columns:
            _w |= f_(pd.to_numeric(d[c_], errors='coerce')).fillna(False).values
    d['_weak'] = _w
    _gt = lambda f: pd.to_numeric(d[f], errors='coerce') if f in d.columns else pd.Series(np.nan, index=d.index)
    d['_risky'] = risky_mask_raw(_gt).values   # 2026-12-08
    _a, _b = pullback_moon_raw(_gt)   # 2026-12-09
    d['_pb1'], d['_pb2'] = _a.values, _b.values
    return d


def _opm_cap(g, n, cap):
    out, cnt = [], {}
    for i, sec in zip(g.index, g['sector']):
        if sec and cnt.get(sec, 0) >= cap:
            continue
        cnt[sec] = cnt.get(sec, 0) + 1
        out.append(i)
        if len(out) >= n:
            break
    return g.loc[out]


def _opm_factor(g, n, cap, exclude=(), weak=False):
    x = g[g['rs6_1'].notna() & ~g['_chase'] & ~g['stockId'].isin(list(exclude))]
    if weak:
        x = x[~x['_weak']]
    if x['fscore'].notna().mean() > 0.3:
        x = x[x['fscore'] >= 6]
    return _opm_cap(x.sort_values('_f', ascending=False), n, cap)


def _opm_stable(g, n, cap, exclude=()):
    x = g[g['rs6_1'].notna() & (g['_vq'] <= 0.3) & ~g['_chase'] & ~g['stockId'].isin(list(exclude))]
    if x['fscore'].notna().mean() > 0.3:
        x = x[x['fscore'] >= 6]
    return _opm_cap(x.sort_values('_f', ascending=False), n, cap)


def _opm_moon(g, n, exclude=()):
    x = g[g['_moon'].notna() & ~g['stockId'].isin(list(exclude))]
    return x.sort_values(['_moon', '_f'], ascending=False).head(n)


def _opm_period(g):
    """一個換股日 → {模式: 20日報酬%}（已扣成本，空的部位用現金）"""
    mean = lambda x, col='ret20d': float(x[col].mean()) if len(x) else np.nan
    f10, f20, f5, f5c1 = _opm_factor(g, 10, 5), _opm_factor(g, 20, 5), _opm_factor(g, 5, 5), _opm_factor(g, 5, 1)
    s5, s10 = _opm_stable(g, 5, 1), _opm_stable(g, 10, 3, f10['stockId'])
    m5 = _opm_moon(g, 5)
    f2 = _opm_factor(g, 2, 1)
    s2 = _opm_stable(g, 2, 1, f2['stockId'])
    m1 = _opm_moon(g, 1, list(f2['stockId']) + list(s2['stockId']))
    mix5 = list(f2['ret20d']) + list(s2['ret20d']) + list(m1['_tp30'])
    m10c = _opm_moon(g, 5, f10['stockId'])
    c1 = [(0.5, mean(f10)), (0.4, mean(s10)), (0.1, mean(m10c, '_tp30'))]
    c1v = sum(w * (v if np.isfinite(v) else mean(f10)) for w, v in c1)
    f10w = _opm_factor(g, 10, 5, weak=True)
    _rk = f10['_risky'].values.astype(bool) if len(f10) else np.array([], bool)
    _wt = np.where(_rk, 0.5, 1.0)
    f10h = float((f10['ret20d'].values * _wt).sum() / _wt.sum()) if len(f10) else np.nan
    f10x = float(f10.loc[~_rk, 'ret20d'].mean()) if (~_rk).any() else np.nan
    _x = g[~g['_risky'].astype(bool)]
    f10n = _opm_factor(_x, 10, 5)
    f10b = _opm_factor(g[g['stockId'].astype(str).str.upper().isin(set(SP500_LIST) | set(NASDAQ100_LIST))], 10, 5)
    _gq = g[g['stockId'].astype(str).str.upper().isin(set(NASDAQ100_LIST))]
    f10q, f5q = _opm_factor(_gq, 10, 5), _opm_factor(_gq, 5, 5)
    pb1 = g[g['_pb1'].astype(bool)].sort_values('_f', ascending=False).head(5)
    pb2 = g[g['_pb2'].astype(bool)].sort_values('_f', ascending=False).head(5)
    out = {'全部股票等權（基準）': float(g['ret20d'].mean()) + OPM_COST,
           '因子前20': mean(f20), '因子前10（不排除）': mean(f10), '因子前10（🧹排除近高點／低Beta／平淡）': mean(f10w), '因子前10（⚠️高風險權重減半）': f10h, '因子前10（⚠️高風險不買、不遞補）': f10x, '因子前10（全市場・排除⚠️高風險、遞補）': mean(f10n), '因子前10（S&P500＋NDX 內，目前成分股）': mean(f10b), '因子前10（Nasdaq-100 內）': mean(f10q), '因子前5（Nasdaq-100 內）': mean(f5q), '🎯回檔飆股★ 前5（沒有就空手）': mean(pb1), '🎯🎯恐慌回檔飆股★★ 前5（沒有就空手）': mean(pb2), '因子前5（同類≤5）': mean(f5),
           '因子前5（每類1檔）': mean(f5c1), '混合5（因子2＋穩健2＋飆股1）': float(np.mean(mix5)) if mix5 else np.nan,
           '穩健5（每類1檔）': mean(s5), '飆股前5（+30%停利）': mean(m5, '_tp30'),
           '50因子10＋40穩健10＋10飆股': c1v}
    if g['_tp30sl15'].notna().any():
        out['飆股前5（+30%停利／−15%停損）'] = mean(m5, '_tp30sl15')
    return {k: (v - OPM_COST if np.isfinite(v) else OPM_CASH) for k, v in out.items()}


def _opm_insured(spy):
    """SPY 收盤 [(date, close)] → {date: 保險是否啟動}"""
    if not spy or len(spy) < 230:
        return None
    ds = [x[0] for x in spy]
    c = np.array([x[1] for x in spy], float)
    ma = pd.Series(c).rolling(200).mean().values
    on = {}
    for i in range(220, len(c)):
        on[ds[i]] = bool(c[i] < ma[i] and ma[i] < ma[i - 20])
    return on


def op_modes_backtest(df, K, spy=None, starts=10):
    d = _opm_prep(df, K)
    dates = sorted(d['evalDate'].astype(str).unique())
    if len(dates) < OPM_STEP * 3:
        return None, '回測期間太短（至少要約 60 個交易日）'
    G = {k: v for k, v in d.groupby(d['evalDate'].astype(str))}
    ins = _opm_insured(spy)
    per = {}
    for dd in dates:
        per[dd] = _opm_period(G[dd])
        if ins is not None:
            on = ins.get(dd)
            if on is None:   # 找最近一個之前的交易日
                prev = [x for x in ins if x <= dd]
                on = ins[max(prev)] if prev else False
            for k in ('因子前5（每類1檔）', '混合5（因子2＋穩健2＋飆股1）', '因子前10（不排除）', '因子前10（🧹排除近高點／低Beta／平淡）', '50因子10＋40穩健10＋10飆股'):
                v = per[dd][k]
                per[dd][k + '＋保險'] = 0.5 * v + 0.5 * OPM_CASH if on else v
            per[dd]['_ins'] = on
    modes = [k for k in per[dates[0]] if not k.startswith('_')]
    step = max(1, OPM_STEP // starts)
    res = {k: [] for k in modes}
    for o in range(0, OPM_STEP, step):
        sel = dates[o::OPM_STEP]
        if len(sel) < 2:
            continue
        yrs = len(sel) * OPM_STEP / 252
        for k in modes:
            r = np.array([per[x].get(k, OPM_CASH) for x in sel], float) / 100
            eq = np.concatenate([[1.0], np.cumprod(1 + r)])
            res[k].append(((eq[-1] ** (1 / yrs) - 1) * 100, (eq / np.maximum.accumulate(eq) - 1).min() * 100, (r > 0).mean() * 100))
    rows = []
    for k in modes:
        a = np.array(res[k])
        if not len(a):
            continue
        rows.append({'操作模式': k, '年化%': round(a[:, 0].mean(), 1), '起點不同的年化範圍': f'{a[:, 0].min():+.0f}～{a[:, 0].max():+.0f}',
                     '平均最大回撤%': round(a[:, 1].mean(), 1), '最差回撤%': round(a[:, 1].min(), 1),
                     '報酬／回撤': round(a[:, 0].mean() / abs(a[:, 1].mean()), 2) if a[:, 1].mean() < 0 else None,
                     '每期勝率%': round(a[:, 2].mean())})
    note = ''
    if ins is not None:
        note = f"保險啟動期間：{np.mean([per[x].get('_ins', False) for x in dates]) * 100:.0f}% 的換股日"
    return pd.DataFrame(rows), note


def render_backtest(st, ss, K):
    df = ss.get('bt_df')
    if df is None or not len(df):
        st.info('點擊左側「🔬 執行歷史回測」，或載入先前匯出的回測原始紀錄。')
        return
    df_all = add_derived(df)
    d0, d1 = str(df_all['evalDate'].min()), str(df_all['evalDate'].max())
    st.subheader('🔬 歷史回測分析結果')
    st.caption(f"共 {len(df_all):,} 筆評估紀錄（{d0} ～ {d1}），{df_all['stockId'].nunique()} 檔股票")
    if len(df_all) > 450_000:
        st.warning(f'⚠️ 資料量 {len(df_all):,} 筆偏大，Streamlit Cloud（記憶體約1GB）可能跑不動而當掉。'
                   '可以先只載入其中兩段，或回測時提高流動性門檻／最低股價減少筆數。')
    # 原始紀錄檔按了才產生（全美股約20萬筆，每次重跑都先壓一次檔會多花十幾秒和幾百MB記憶體）
    if ss.get('_bt_csv_sig') == ss.get('bt_ver') and ss.get('_bt_csv'):
        st.download_button('💾 下載回測原始紀錄（.csv.gz，之後可直接載入，不用重抓）', ss['_bt_csv'],
                           file_name=f'美股回測原始紀錄{("_" + ss["bt_seg_label"]) if ss.get("bt_seg_label") else ""}_{dt.date.today()}.csv.gz', key='dl_btcsv')
    elif st.button('💾 產生回測原始紀錄檔（之後可直接載入，不用重抓）', key='mk_btcsv'):
        with st.spinner('壓縮中…'):
            ss['_bt_csv'] = bt_csv_gz(df_all)
            ss['_bt_csv_sig'] = ss.get('bt_ver')
        st.rerun()

    st.markdown('##### ⚙️ 分析篩選（套用到下面所有統計；改了不用重抓資料）')
    a1, a2 = st.columns(2)
    minpx = a1.number_input('最低股價（美元，0＝不篩）', 0.0, 1000.0, ANALYSIS_DEFAULTS['min_px'], 1.0, key='an_minpx',
                            help='以評估當天收盤價篩選，排除雞蛋水餃股')
    wlbl = a2.selectbox('報酬極端值處理', list(WINSOR_OPTIONS), key='an_wins',
                        help='截尾＝把最極端的報酬壓到分位數上下限（winsorize），平均報酬與t值不會被少數暴漲股拉歪；勝率與中位數不受影響。飆股搜尋一律用原始報酬。')
    df, df_raw, cuts, dropped = prep_analysis_df(df_all, float(minpx), WINSOR_OPTIONS[wlbl])
    fk = (float(minpx), WINSOR_OPTIONS[wlbl])   # 快取鍵：篩選條件不同就重算
    if not len(df):
        st.warning('篩選後沒有任何紀錄，請調低最低股價。')
        return
    cut_txt = '　'.join(f'{h}日 {lo:+.1f}%～{hi:+.1f}%' for h, (lo, hi) in cuts.items())
    st.caption(f"篩選後 {len(df):,} 筆（{df['stockId'].nunique()} 檔；股價<{minpx:g} 排除 {dropped:,} 筆）"
               + (f"｜截尾範圍：{cut_txt}" if cuts else '｜報酬未截尾'))

    def show(title, t, note=None):
        st.markdown(f'##### {title}')
        if note:
            st.caption(note)
        if t is None or not len(t):
            st.caption('（無資料）')
        else:
            st.dataframe(t, hide_index=True, use_container_width=True)

    show('📏 全體基準（所有評估紀錄）', baseline_row(df), '以下各訊號都跟這一列比，高於基準才代表訊號有用。平均報酬為截尾後；中位數不受極端值影響。')
    show('📊 評分區間 vs 實際報酬', score_buckets(df))
    show('🧮 訊號堆疊數量 vs 實際報酬（Confluence Count）', confluence_table(df),
         '同一時間點同時觸發的獨立訊號數（型態剛形成、KDJ交叉、MACD黃金交叉、布林極端位置、爆量，最多5個）。')
    for title, fld, lbl in [('🚀 「強勢突破盤」', 'isBreakout', '強勢突破盤'), ('🎯 「跌深反彈盤」', 'isPullbackRebound', '跌深反彈盤'),
                            ('⚡ 「MACD近3日內黃金交叉」', 'goldenCrossRecent', 'MACD黃金交叉'),
                            ('🟢 「KDJ近3日內黃金交叉」', 'kdjGoldenCrossRecent', 'KDJ黃金交叉'),
                            ('🔴 「KDJ近3日內死亡交叉」', 'kdjDeathCrossRecent', 'KDJ死亡交叉'),
                            ('💪 「相對強弱(vs大盤SPY，20日)」', 'relStrengthPositive', '相對強弱為正'),
                            ('📊 「爆量(≥1.5倍均量)」', 'volSurge15', '爆量1.5倍'), ('📊 「爆量(≥2倍均量)」', 'volSurge2', '爆量2倍'),
                            ('📉 「地量(≤0.5倍均量)」', 'volLow05', '地量'),
                            ('📈 「量能區間高檔(≥90百分位)」', 'volRangeHigh90', '量能區間高檔'),
                            ('📉 「量能區間低檔(≤10百分位)」', 'volRangeLow10', '量能區間低檔')]:
        t = tag_hitrate(df, fld, lbl)
        if len(t):
            show(title + '標記 vs 實際報酬', t)
    if 'vpBuySupport' in df:
        st.markdown('##### 📊 個股分價量表（POC）訊號 vs 實際報酬')
        st.caption('⚠️ 美股 2026-09-27 回測：四個分價量表訊號單獨都沒有超額報酬，已不當組合搜尋條件（USE_VP_FLAGS_US）。'
                   '以成交量最大價位區（POC）為界：守穩POC買進、突破POC追價買進、反彈POC遇壓賣出、破位停損賣出（帶量長黑跌破POC）。')
        st.dataframe(pd.concat([tag_hitrate(df, f, l) for f, l in VP_LABELS.items()], ignore_index=True),
                     hide_index=True, use_container_width=True)
    for title, fld, lbl in [('🌐 「大盤站上20日均線」', 'benchmarkAbove20', '大盤站上20日均線'),
                            ('🌐 「大盤站上60日均線」', 'benchmarkAbove60', '大盤站上60日均線'),
                            ('🏭 「類股站上20日均線」', 'sectorAbove20', '類股站上20日均線'),
                            ('🏭 「類股站上60日均線」', 'sectorAbove60', '類股站上60日均線'),
                            ('🔍 「型態突破確認」', 'patternBreakout', '型態突破確認'),
                            ('🔥 「型態剛形成(剛突破)」', 'patternJustBroke', '型態剛形成'),
                            ('✅ 「回後買上漲全通過」', 'pbAllPass', '回後買上漲全通過')]:
        t = tag_hitrate(df, fld, lbl)
        if len(t):
            show(title + '標記 vs 實際報酬', t)
    show('📐 15種型態各自「剛形成」vs 實際報酬', bt_memo(ss, 'pat', fk + (), lambda: pattern_hits(df)), '依樣本數排序，樣本數<10筆的不列出。')
    show('🆕 新增技術面條件 vs 實際報酬（52週高點／均線多頭排列／布林收窄／向上跳空）',
         bt_memo(ss, 'newtech', fk + (), lambda: new_tech_table(df)),
         '52週高點需要約一年的歷史，回測會自動多抓資料；資料不足的評估點不列入「是／否」。')

    st.markdown('##### 🎛️ 參數網格搜尋（單一評分公式的權重調整）')
    gh = st.selectbox('優化目標天數', HORIZONS, index=1, key='gh', format_func=lambda h: f'{h}日')
    st.caption('⚠️ 在已收集的歷史資料上找「表現較好」的參數組合，樣本有限時容易過度適配，僅供方向參考。')
    st.dataframe(bt_memo(ss, 'grid', fk + (gh,), lambda: grid_search(df, gh)), hide_index=True, use_container_width=True)

    # ── 多因子複選搜尋 ──
    st.markdown('##### 🧩 多因子複選搜尋（找出哪幾項欄位組合起來勝率最高）')
    c1, c2, c3, c4, c5, c6 = st.columns(6)
    ch = c1.selectbox('優化目標天數', HORIZONS, index=1, key='ch', format_func=lambda h: f'{h}日')
    cwr = c2.number_input('勝率門檻(%)', 0.0, 100.0, 50.0, 5.0, key='cwr')
    cms = c3.number_input('最少樣本數', 5, 5000, 50, 5, key='cms')
    csort = c4.selectbox('排序依據', ['t值(同日調整)', '勝率'], key='csort',
                         help='t值(同日調整)：優先列出扣掉同一天大盤後仍然比較強的「選股型」組合；勝率：舊排序，容易被擇時型組合佔滿')
    cmt = c5.number_input('t值門檻', -10.0, 20.0, 1.0, 0.5, key='cmt',
                          help='排除 t值(同日調整) 低於門檻的組合（t<1：扣掉同一天大盤後幾乎沒有超額報酬，勝率多半只是跟著大盤）')
    cred = c6.checkbox('排除冗餘組合', True, key='cred', help='多加一個條件後樣本完全沒變（例如「母子懷抱剛形成」必然也是「型態剛形成」），這種組合不重複列出')
    if not bt_memo_ready(ss, 'combo', fk + (ch, int(cms), float(cwr), cred, csort)) and not st.button('🧩 開始多因子搜尋', key='run_combo', type='primary'):
        st.info(f'回測資料共 {len(df):,} 筆；多因子搜尋需要 1～3 分鐘、也比較吃記憶體，按上方按鈕才開始計算（同一組參數算過一次就會記住，改參數要再按一次）。')
    else:
        with st.spinner('多因子複選搜尋計算中…'):
            res, tested, base = bt_memo(ss, 'combo', fk + (ch, int(cms), float(cwr), cred, csort),
                                        lambda: combo_search(df, ch, 3, int(cms), float(cwr), cred, 't' if csort.startswith('t') else 'win'))
        n_before_t = len(res)
        if len(res) and 't值(同日調整)' in res.columns:
            res = res[res['t值(同日調整)'] >= float(cmt)].reset_index(drop=True)
        cboth = st.checkbox('只列各段 t值都 ≥ 2 的組合（✅ 各段一致）', False, key='cboth',
                            help='回測期間依評估日切段（資料超過18個月切三段，否則前後兩半），各段各自算同日調整 t 值。'
                                 '每段都 ≥2 代表不是單一段行情造成的巧合，最值得相信')
        if cboth and len(res) and '各段一致' in res.columns:
            res = res[res['各段一致'] == '✅'].reset_index(drop=True)
        if len(res):
            res.insert(1, '類型', res['條件組合'].map(lambda s: combo_type_label([x.strip() for x in s.split('＋')])))
        if base:
            st.caption(f"全體基準（{ch}日）：樣本 {base['n']:,}　平均報酬 {base['avg']:.2f}%　勝率 {base['win']:.1f}%　中位數 {base['median']:.2f}%　"
                       f"｜共測試 {tested:,} 種組合，勝率≥{cwr:.0f}% 的 {n_before_t:,} 組，再排除 t值<{cmt:g} 後剩 {len(res):,} 組"
                       + (f"｜{base['parts']}（✅＝每段 t 都 ≥2，⚠️k/n＝n段中有k段達標）。" if base.get('parts') else '。')
                       + '⚠️ 測試組合越多，純運氣突出的也越多。「同日超額報酬」＝每筆報酬扣掉同一天全部紀錄的平均，t值也用它算，已排除大盤齊漲齊跌；t>2 較可信。')
        st.dataframe(res, hide_index=True, use_container_width=True, height=420)
        if len(res):
            st.download_button('📥 匯出 Excel', df_to_excel_bytes(res, '多因子複選搜尋'),
                               file_name=f'多因子複選搜尋_勝率{cwr:.0f}%以上_t{cmt:g}以上_{dt.date.today()}.xlsx', key='dl_combo')


    # ── 飆股搜尋 ──
    # 2026-12-07 🧺 操作模式回測
    st.markdown('##### 🧺 操作模式回測（只買5檔、混合配置，每20個交易日換股）')
    st.caption('用這次的回測原始紀錄模擬持股組合：10 個不同起始日各跑一次（列出平均與範圍），每期扣 0.2% 成本，報酬未截尾。'
               '要算「保險」需抓 SPY（用左側 FMP Key，1 次 API）。'
               '需要勾過「💎 財報品質」才有應計比率／F分數；新版回測（2026-12-06b 起）才有逐日判斷的 +30%／−15% 飆股出場。')
    o1, o2 = st.columns([1, 3])
    _opm_spy = o1.checkbox('🛡️ 加算保險（抓 SPY）', True, key='opm_spy')
    _opm_key = fk + ('opm', _opm_spy)
    if not bt_memo_ready(ss, 'opm', _opm_key) and not o2.button('🧺 開始操作模式回測', key='run_opm', type='primary'):
        st.info('按上方按鈕開始計算（約 30 秒～2 分鐘）。')
    else:
        def _opm_run():
            spy = None
            if _opm_spy and (ss.get('token') or '').strip():
                try:
                    _s = dt.date.fromisoformat(d0[:10]) - dt.timedelta(days=420)
                    spy = [(x['date'], x['close']) for x in fetch_price('SPY', ss['token'].strip(), start=_s,
                                                                         end=dt.date.fromisoformat(d1[:10]) + dt.timedelta(days=5))]
                except Exception:  # noqa
                    spy = None
            return op_modes_backtest(df_raw, K, spy)
        with st.spinner('操作模式回測計算中…'):
            _om, _on = bt_memo(ss, 'opm', _opm_key, _opm_run)
        if _om is None:
            st.warning(_on)
        else:
            st.dataframe(_om, hide_index=True, use_container_width=True)
            st.caption((_on + '。' if _on else '') +
                       '解讀：5 檔的結果受起始日影響很大（看「範圍」欄），請用多段回測一起看。'
                       '離線回測參考（2024/11～2026/10）：因子前10 +29.2%／回撤 −32.5%；組合B（50因子10＋40QQQ＋10飆股，要另外看 QQQ）+25.7%／−24.4%；'
                       '因子前5每類1檔 +8.9%／−39.4%；混合5 +3.0%／−34.5%（5 檔都比 10 檔差：排名最前的幾檔常是最極端、最容易回檔的動能股）；'
                       '2008 崩盤加保險：回撤約 −16～−19%（不加 −32～−37%）。')
            st.download_button('📥 匯出 Excel', df_to_excel_bytes(_om, '操作模式回測'),
                               file_name=f'操作模式回測_{ss.get("bt_seg_label") or ""}_{dt.date.today()}.xlsx', key='dl_opm')

    st.markdown('##### 🚀 飆股搜尋（找出最容易出現大行情的組合）')
    d1, d2, d3, d4, d5 = st.columns(5)
    mh = d1.selectbox('天數', HORIZONS, index=1, key='mh', format_func=lambda h: f'{h}日')
    mthr = d2.number_input('漲幅門檻(%)', 5.0, 200.0, 30.0, 5.0, key='mthr')
    mpct = d3.number_input('飆股比例門檻(%)', 0.0, 100.0, 10.0, 1.0, key='mpct')
    mms = d4.number_input('最少樣本數', 5, 5000, 20, 5, key='mms')
    mred = d5.checkbox('排除冗餘組合', True, key='mred')
    if not bt_memo_ready(ss, 'moon', fk + (mh, float(mthr), int(mms), float(mpct), mred)) and not st.button('🚀 開始飆股搜尋', key='run_moon', type='primary'):
        st.info(f'回測資料共 {len(df):,} 筆；飆股搜尋需要 1～3 分鐘、也比較吃記憶體，按上方按鈕才開始計算（同一組參數算過一次就會記住，改參數要再按一次）。')
    else:
        with st.spinner('飆股搜尋計算中…'):
            mres, mtested, mbase = bt_memo(ss, 'moon', fk + (mh, float(mthr), int(mms), float(mpct), mred),
                                           lambda: moonshot_search(df_raw, mh, float(mthr), 3, int(mms), float(mpct), mred))
        if mbase:
            st.caption(f"全體基準（{mh}日漲幅>{mthr:.0f}%）：{mbase['n']:,} 筆中 {mbase['moonN']:,} 次飆股，"
                       f"基準飆股比例 {mbase['pct']:.2f}%　｜共測試 {mtested:,} 種組合，達標 {len(mres):,} 組"
                       + (f"｜{mbase['parts']}，每段飆股比例都高才可信。" if mbase.get('parts') else '。')
                       + '「倍數」＝組合飆股比例÷基準；飆股是稀有事件，飆股次數只有個位數的不建議當真。')
        st.dataframe(mres, hide_index=True, use_container_width=True, height=420)
        if len(mres):
            st.download_button('📥 匯出 Excel', df_to_excel_bytes(mres, '飆股搜尋'),
                               file_name=f'飆股搜尋_比例{mpct:.0f}%以上_{dt.date.today()}.xlsx', key='dl_moon')



# ════════════════════════════════════════════════════════════════════
#  內建清單與指定追蹤組合（由美股 HTML 版搬過來）
# ════════════════════════════════════════════════════════════════════
SP500_LIST = [
    "MMM", "AOS", "ABT", "ABBV", "ACN", "ADBE", "AMD", "AES", "AFL", "A", "APD", "ABNB", "AKAM", "ALB", "ARE", "ALGN", "ALLE", "LNT", "ALL", "GOOGL",
    "GOOG", "MO", "AMZN", "AMCR", "AEE", "AEP", "AXP", "AIG", "AMT", "AWK", "AMP", "AME", "AMGN", "APH", "ADI", "AON", "APA", "APO", "AAPL", "AMAT",
    "APP", "APTV", "ACGL", "ADM", "ARES", "ANET", "AJG", "AIZ", "T", "ATO", "ADSK", "ADP", "AZO", "AVB", "AVY", "AXON", "BKR", "BALL", "BAC", "BAX",
    "BDX", "BRK.B", "BBY", "TECH", "BIIB", "BLK", "BX", "XYZ", "BNY", "BA", "BKNG", "BSX", "BMY", "AVGO", "BR", "BRO", "BF.B", "BLDR", "BG", "BXP",
    "CHRW", "CDNS", "CPT", "COF", "CAH", "CCL", "CARR", "CVNA", "CASY", "CAT", "CBOE", "CBRE", "CDW", "COR", "CNC", "CNP", "CF", "CRL", "SCHW", "CHTR",
    "CVX", "CMG", "CB", "CHD", "CIEN", "CI", "CINF", "CTAS", "CSCO", "C", "CFG", "CLX", "CME", "CMS", "KO", "CTSH", "COHR", "COIN", "CL", "CMCSA",
    "FIX", "COP", "ED", "STZ", "CEG", "COO", "CPRT", "GLW", "CPAY", "CTVA", "CSGP", "COST", "CRH", "CRWD", "CCI", "CSX", "CMI", "CVS", "DHR", "DRI",
    "DDOG", "DVA", "DECK", "DE", "DELL", "DAL", "DVN", "DXCM", "FANG", "DLR", "DG", "DLTR", "D", "DPZ", "DASH", "DOV", "DOW", "DHI", "DTE", "DUK",
    "DD", "ETN", "EBAY", "ECHO", "ECL", "EIX", "EW", "EA", "ELV", "EME", "EMR", "ETR", "EOG", "EQT", "EFX", "EQIX", "EQR", "ERIE", "ESS", "EL",
    "EG", "EVRG", "ES", "EXC", "EXE", "EXPE", "EXPD", "EXR", "XOM", "FFIV", "FDS", "FICO", "FAST", "FRT", "FDX", "FDXF", "FIS", "FITB", "FSLR", "FE",
    "FISV", "FLEX", "F", "FTNT", "FTV", "FOXA", "FOX", "BEN", "FCX", "GRMN", "IT", "GE", "GEHC", "GEV", "GEN", "GNRC", "GD", "GIS", "GM", "GPC",
    "GILD", "GPN", "GL", "GDDY", "GS", "HAL", "HIG", "HAS", "HCA", "DOC", "HSIC", "HSY", "HPE", "HLT", "HD", "HONA", "HON", "HRL", "HST", "HWM",
    "HPQ", "HUBB", "HUM", "HBAN", "HII", "IBM", "IEX", "IDXX", "ITW", "INCY", "IR", "PODD", "INTC", "IBKR", "ICE", "IFF", "IP", "INTU", "ISRG", "IVZ",
    "INVH", "IQV", "IRM", "JBHT", "JBL", "JKHY", "J", "JNJ", "JCI", "JPM", "KVUE", "KDP", "KEY", "KEYS", "KMB", "KIM", "KMI", "KKR", "KLAC", "KHC",
    "KR", "LHX", "LH", "LRCX", "LVS", "LDOS", "LEN", "LII", "LLY", "LIN", "LYV", "LMT", "L", "LOW", "LULU", "LITE", "LYB", "MTB", "MPC", "MAR",
    "MRSH", "MLM", "MRVL", "MAS", "MA", "MKC", "MCD", "MCK", "MDT", "MRK", "META", "MET", "MTD", "MGM", "MCHP", "MU", "MSFT", "MAA", "MRNA", "TAP",
    "MDLZ", "MPWR", "MNST", "MCO", "MS", "MOS", "MSI", "MSCI", "NDAQ", "NTAP", "NFLX", "NEM", "NWSA", "NWS", "NEE", "NKE", "NI", "NDSN", "NSC", "NTRS",
    "NOC", "NCLH", "NRG", "NUE", "NVDA", "NVR", "NXPI", "ORLY", "OXY", "ODFL", "OMC", "ON", "OKE", "ORCL", "OTIS", "PCAR", "PKG", "PLTR", "PANW", "PSKY",
    "PH", "PAYX", "PYPL", "PNR", "PEP", "PFE", "PCG", "PM", "PSX", "PNW", "PNC", "PPG", "PPL", "PFG", "PG", "PGR", "PLD", "PRU", "PEG", "PTC",
    "PSA", "PHM", "PWR", "QCOM", "DGX", "Q", "RL", "RJF", "RTX", "O", "REG", "REGN", "RF", "RSG", "RMD", "RVTY", "HOOD", "ROK", "ROL", "ROP",
    "ROST", "RCL", "SPGI", "CRM", "SNDK", "SBAC", "SLB", "STX", "SRE", "NOW", "SHW", "SPG", "SWKS", "SJM", "SW", "SNA", "SOLV", "SO", "LUV", "SWK",
    "SBUX", "STT", "STLD", "STE", "SYK", "SMCI", "SYF", "SNPS", "SYY", "TMUS", "TROW", "TTWO", "TPR", "TRGP", "TGT", "TEL", "TDY", "TER", "TSLA", "TXN",
    "TPL", "TXT", "TMO", "TJX", "TKO", "TTD", "TSCO", "TT", "TDG", "TRV", "TRMB", "TFC", "TYL", "TSN", "USB", "UBER", "UDR", "ULTA", "UNP", "UAL",
    "UPS", "URI", "UNH", "UHS", "VLO", "VEEV", "VTR", "VLTO", "VRSN", "VRSK", "VZ", "VRTX", "VRT", "VTRS", "VICI", "V", "VST", "VMC", "WRB", "GWW",
    "WAB", "WMT", "DIS", "WBD", "WM", "WAT", "WEC", "WFC", "WELL", "WST", "WDC", "WY", "WSM", "WMB", "WTW", "WDAY", "WYNN", "XEL", "XYL", "YUM",
    "ZBRA", "ZBH", "ZTS",
]
SP500_NAMES = {
    "MMM": "3M",
    "AOS": "A. O. Smith",
    "ABT": "Abbott Laboratories",
    "ABBV": "AbbVie",
    "ACN": "Accenture",
    "ADBE": "Adobe Inc.",
    "AMD": "Advanced Micro Devices",
    "AES": "AES Corporation",
    "AFL": "Aflac",
    "A": "Agilent Technologies",
    "APD": "Air Products",
    "ABNB": "Airbnb",
    "AKAM": "Akamai Technologies",
    "ALB": "Albemarle Corporation",
    "ARE": "Alexandria Real Estate Equities",
    "ALGN": "Align Technology",
    "ALLE": "Allegion",
    "LNT": "Alliant Energy",
    "ALL": "Allstate",
    "GOOGL": "Alphabet Inc. (Class A)",
    "GOOG": "Alphabet Inc. (Class C)",
    "MO": "Altria",
    "AMZN": "Amazon",
    "AMCR": "Amcor",
    "AEE": "Ameren",
    "AEP": "American Electric Power",
    "AXP": "American Express",
    "AIG": "American International Group",
    "AMT": "American Tower",
    "AWK": "American Water Works",
    "AMP": "Ameriprise Financial",
    "AME": "Ametek",
    "AMGN": "Amgen",
    "APH": "Amphenol",
    "ADI": "Analog Devices",
    "AON": "Aon plc",
    "APA": "APA Corporation",
    "APO": "Apollo Global Management",
    "AAPL": "Apple Inc.",
    "AMAT": "Applied Materials",
    "APP": "AppLovin",
    "APTV": "Aptiv",
    "ACGL": "Arch Capital Group",
    "ADM": "Archer Daniels Midland",
    "ARES": "Ares Management",
    "ANET": "Arista Networks",
    "AJG": "Arthur J. Gallagher & Co.",
    "AIZ": "Assurant",
    "T": "AT&T",
    "ATO": "Atmos Energy",
    "ADSK": "Autodesk",
    "ADP": "Automatic Data Processing",
    "AZO": "AutoZone",
    "AVB": "AvalonBay Communities",
    "AVY": "Avery Dennison",
    "AXON": "Axon Enterprise",
    "BKR": "Baker Hughes",
    "BALL": "Ball Corporation",
    "BAC": "Bank of America",
    "BAX": "Baxter International",
    "BDX": "Becton Dickinson",
    "BRK.B": "Berkshire Hathaway",
    "BBY": "Best Buy",
    "TECH": "Bio-Techne",
    "BIIB": "Biogen",
    "BLK": "BlackRock",
    "BX": "Blackstone Inc.",
    "XYZ": "Block Inc.",
    "BNY": "BNY Mellon",
    "BA": "Boeing",
    "BKNG": "Booking Holdings",
    "BSX": "Boston Scientific",
    "BMY": "Bristol Myers Squibb",
    "AVGO": "Broadcom",
    "BR": "Broadridge Financial Solutions",
    "BRO": "Brown & Brown",
    "BF.B": "Brown-Forman",
    "BLDR": "Builders FirstSource",
    "BG": "Bunge Global",
    "BXP": "BXP Inc.",
    "CHRW": "C.H. Robinson",
    "CDNS": "Cadence Design Systems",
    "CPT": "Camden Property Trust",
    "COF": "Capital One",
    "CAH": "Cardinal Health",
    "CCL": "Carnival Corporation",
    "CARR": "Carrier Global",
    "CVNA": "Carvana",
    "CASY": "Casey's",
    "CAT": "Caterpillar Inc.",
    "CBOE": "Cboe Global Markets",
    "CBRE": "CBRE Group",
    "CDW": "CDW Corporation",
    "COR": "Cencora",
    "CNC": "Centene Corporation",
    "CNP": "CenterPoint Energy",
    "CF": "CF Industries",
    "CRL": "Charles River Laboratories",
    "SCHW": "Charles Schwab Corporation",
    "CHTR": "Charter Communications",
    "CVX": "Chevron Corporation",
    "CMG": "Chipotle Mexican Grill",
    "CB": "Chubb Limited",
    "CHD": "Church & Dwight",
    "CIEN": "Ciena",
    "CI": "Cigna",
    "CINF": "Cincinnati Financial",
    "CTAS": "Cintas",
    "CSCO": "Cisco",
    "C": "Citigroup",
    "CFG": "Citizens Financial Group",
    "CLX": "Clorox",
    "CME": "CME Group",
    "CMS": "CMS Energy",
    "KO": "Coca-Cola Company",
    "CTSH": "Cognizant",
    "COHR": "Coherent Corp.",
    "COIN": "Coinbase",
    "CL": "Colgate-Palmolive",
    "CMCSA": "Comcast",
    "FIX": "Comfort Systems USA",
    "COP": "ConocoPhillips",
    "ED": "Consolidated Edison",
    "STZ": "Constellation Brands",
    "CEG": "Constellation Energy",
    "COO": "Cooper Companies",
    "CPRT": "Copart",
    "GLW": "Corning Inc.",
    "CPAY": "Corpay",
    "CTVA": "Corteva",
    "CSGP": "CoStar Group",
    "COST": "Costco",
    "CRH": "CRH plc",
    "CRWD": "CrowdStrike",
    "CCI": "Crown Castle",
    "CSX": "CSX Corporation",
    "CMI": "Cummins",
    "CVS": "CVS Health",
    "DHR": "Danaher Corporation",
    "DRI": "Darden Restaurants",
    "DDOG": "Datadog",
    "DVA": "DaVita",
    "DECK": "Deckers Brands",
    "DE": "Deere & Company",
    "DELL": "Dell Technologies",
    "DAL": "Delta Air Lines",
    "DVN": "Devon Energy",
    "DXCM": "Dexcom",
    "FANG": "Diamondback Energy",
    "DLR": "Digital Realty",
    "DG": "Dollar General",
    "DLTR": "Dollar Tree",
    "D": "Dominion Energy",
    "DPZ": "Domino's",
    "DASH": "DoorDash",
    "DOV": "Dover Corporation",
    "DOW": "Dow Inc.",
    "DHI": "D.R. Horton",
    "DTE": "DTE Energy",
    "DUK": "Duke Energy",
    "DD": "DuPont",
    "ETN": "Eaton Corporation",
    "EBAY": "eBay Inc.",
    "ECHO": "EchoStar",
    "ECL": "Ecolab",
    "EIX": "Edison International",
    "EW": "Edwards Lifesciences",
    "EA": "Electronic Arts",
    "ELV": "Elevance Health",
    "EME": "Emcor",
    "EMR": "Emerson Electric",
    "ETR": "Entergy",
    "EOG": "EOG Resources",
    "EQT": "EQT Corporation",
    "EFX": "Equifax",
    "EQIX": "Equinix",
    "EQR": "Equity Residential",
    "ERIE": "Erie Indemnity",
    "ESS": "Essex Property Trust",
    "EL": "Estee Lauder Companies",
    "EG": "Everest Group",
    "EVRG": "Evergy",
    "ES": "Eversource Energy",
    "EXC": "Exelon",
    "EXE": "Expand Energy",
    "EXPE": "Expedia Group",
    "EXPD": "Expeditors International",
    "EXR": "Extra Space Storage",
    "XOM": "ExxonMobil",
    "FFIV": "F5 Inc.",
    "FDS": "FactSet",
    "FICO": "Fair Isaac",
    "FAST": "Fastenal",
    "FRT": "Federal Realty Investment Trust",
    "FDX": "FedEx",
    "FDXF": "FedEx Freight",
    "FIS": "Fidelity National Information Services",
    "FITB": "Fifth Third Bancorp",
    "FSLR": "First Solar",
    "FE": "FirstEnergy",
    "FISV": "Fiserv",
    "FLEX": "Flex Ltd.",
    "F": "Ford Motor Company",
    "FTNT": "Fortinet",
    "FTV": "Fortive",
    "FOXA": "Fox Corporation (Class A)",
    "FOX": "Fox Corporation (Class B)",
    "BEN": "Franklin Resources",
    "FCX": "Freeport-McMoRan",
    "GRMN": "Garmin",
    "IT": "Gartner",
    "GE": "GE Aerospace",
    "GEHC": "GE HealthCare",
    "GEV": "GE Vernova",
    "GEN": "Gen Digital",
    "GNRC": "Generac",
    "GD": "General Dynamics",
    "GIS": "General Mills",
    "GM": "General Motors",
    "GPC": "Genuine Parts Company",
    "GILD": "Gilead Sciences",
    "GPN": "Global Payments",
    "GL": "Globe Life",
    "GDDY": "GoDaddy",
    "GS": "Goldman Sachs",
    "HAL": "Halliburton",
    "HIG": "Hartford",
    "HAS": "Hasbro",
    "HCA": "HCA Healthcare",
    "DOC": "Healthpeak Properties",
    "HSIC": "Henry Schein",
    "HSY": "Hershey Company",
    "HPE": "Hewlett Packard Enterprise",
    "HLT": "Hilton Worldwide",
    "HD": "Home Depot",
    "HONA": "Honeywell Aerospace",
    "HON": "Honeywell Technologies",
    "HRL": "Hormel Foods",
    "HST": "Host Hotels & Resorts",
    "HWM": "Howmet Aerospace",
    "HPQ": "HP Inc.",
    "HUBB": "Hubbell Incorporated",
    "HUM": "Humana",
    "HBAN": "Huntington Bancshares",
    "HII": "Huntington Ingalls Industries",
    "IBM": "IBM",
    "IEX": "IDEX Corporation",
    "IDXX": "Idexx Laboratories",
    "ITW": "Illinois Tool Works",
    "INCY": "Incyte",
    "IR": "Ingersoll Rand",
    "PODD": "Insulet Corporation",
    "INTC": "Intel",
    "IBKR": "Interactive Brokers",
    "ICE": "Intercontinental Exchange",
    "IFF": "International Flavors & Fragrances",
    "IP": "International Paper",
    "INTU": "Intuit",
    "ISRG": "Intuitive Surgical",
    "IVZ": "Invesco",
    "INVH": "Invitation Homes",
    "IQV": "IQVIA",
    "IRM": "Iron Mountain",
    "JBHT": "J.B. Hunt",
    "JBL": "Jabil",
    "JKHY": "Jack Henry & Associates",
    "J": "Jacobs Solutions",
    "JNJ": "Johnson & Johnson",
    "JCI": "Johnson Controls",
    "JPM": "JPMorgan Chase",
    "KVUE": "Kenvue",
    "KDP": "Keurig Dr Pepper",
    "KEY": "KeyCorp",
    "KEYS": "Keysight Technologies",
    "KMB": "Kimberly-Clark",
    "KIM": "Kimco Realty",
    "KMI": "Kinder Morgan",
    "KKR": "KKR & Co.",
    "KLAC": "KLA Corporation",
    "KHC": "Kraft Heinz",
    "KR": "Kroger",
    "LHX": "L3Harris",
    "LH": "Labcorp",
    "LRCX": "Lam Research",
    "LVS": "Las Vegas Sands",
    "LDOS": "Leidos",
    "LEN": "Lennar",
    "LII": "Lennox International",
    "LLY": "Lilly (Eli)",
    "LIN": "Linde plc",
    "LYV": "Live Nation Entertainment",
    "LMT": "Lockheed Martin",
    "L": "Loews Corporation",
    "LOW": "Lowe's",
    "LULU": "Lululemon Athletica",
    "LITE": "Lumentum",
    "LYB": "LyondellBasell",
    "MTB": "M&T Bank",
    "MPC": "Marathon Petroleum",
    "MAR": "Marriott International",
    "MRSH": "Marsh McLennan",
    "MLM": "Martin Marietta Materials",
    "MRVL": "Marvell Technology",
    "MAS": "Masco",
    "MA": "Mastercard",
    "MKC": "McCormick & Company",
    "MCD": "McDonald's",
    "MCK": "McKesson Corporation",
    "MDT": "Medtronic",
    "MRK": "Merck & Co.",
    "META": "Meta Platforms",
    "MET": "MetLife",
    "MTD": "Mettler Toledo",
    "MGM": "MGM Resorts",
    "MCHP": "Microchip Technology",
    "MU": "Micron Technology",
    "MSFT": "Microsoft",
    "MAA": "Mid-America Apartment Communities",
    "MRNA": "Moderna",
    "TAP": "Molson Coors Beverage Company",
    "MDLZ": "Mondelez International",
    "MPWR": "Monolithic Power Systems",
    "MNST": "Monster Beverage",
    "MCO": "Moody's Corporation",
    "MS": "Morgan Stanley",
    "MOS": "Mosaic Company",
    "MSI": "Motorola Solutions",
    "MSCI": "MSCI Inc.",
    "NDAQ": "Nasdaq Inc.",
    "NTAP": "NetApp",
    "NFLX": "Netflix",
    "NEM": "Newmont",
    "NWSA": "News Corp (Class A)",
    "NWS": "News Corp (Class B)",
    "NEE": "NextEra Energy",
    "NKE": "Nike Inc.",
    "NI": "NiSource",
    "NDSN": "Nordson Corporation",
    "NSC": "Norfolk Southern",
    "NTRS": "Northern Trust",
    "NOC": "Northrop Grumman",
    "NCLH": "Norwegian Cruise Line Holdings",
    "NRG": "NRG Energy",
    "NUE": "Nucor",
    "NVDA": "Nvidia",
    "NVR": "NVR Inc.",
    "NXPI": "NXP Semiconductors",
    "ORLY": "O'Reilly Automotive",
    "OXY": "Occidental Petroleum",
    "ODFL": "Old Dominion",
    "OMC": "Omnicom Group",
    "ON": "ON Semiconductor",
    "OKE": "Oneok",
    "ORCL": "Oracle Corporation",
    "OTIS": "Otis Worldwide",
    "PCAR": "Paccar",
    "PKG": "Packaging Corporation of America",
    "PLTR": "Palantir Technologies",
    "PANW": "Palo Alto Networks",
    "PSKY": "Paramount Skydance Corporation",
    "PH": "Parker Hannifin",
    "PAYX": "Paychex",
    "PYPL": "PayPal",
    "PNR": "Pentair",
    "PEP": "PepsiCo",
    "PFE": "Pfizer",
    "PCG": "PG&E Corporation",
    "PM": "Philip Morris International",
    "PSX": "Phillips 66",
    "PNW": "Pinnacle West Capital",
    "PNC": "PNC Financial Services",
    "PPG": "PPG Industries",
    "PPL": "PPL Corporation",
    "PFG": "Principal Financial Group",
    "PG": "Procter & Gamble",
    "PGR": "Progressive Corporation",
    "PLD": "Prologis",
    "PRU": "Prudential Financial",
    "PEG": "Public Service Enterprise Group",
    "PTC": "PTC Inc.",
    "PSA": "Public Storage",
    "PHM": "PulteGroup",
    "PWR": "Quanta Services",
    "QCOM": "Qualcomm",
    "DGX": "Quest Diagnostics",
    "Q": "Qnity Electronics",
    "RL": "Ralph Lauren Corporation",
    "RJF": "Raymond James Financial",
    "RTX": "RTX Corporation",
    "O": "Realty Income",
    "REG": "Regency Centers",
    "REGN": "Regeneron Pharmaceuticals",
    "RF": "Regions Financial Corporation",
    "RSG": "Republic Services",
    "RMD": "ResMed",
    "RVTY": "Revvity",
    "HOOD": "Robinhood Markets",
    "ROK": "Rockwell Automation",
    "ROL": "Rollins Inc.",
    "ROP": "Roper Technologies",
    "ROST": "Ross Stores",
    "RCL": "Royal Caribbean Group",
    "SPGI": "S&P Global",
    "CRM": "Salesforce",
    "SNDK": "Sandisk",
    "SBAC": "SBA Communications",
    "SLB": "Schlumberger",
    "STX": "Seagate Technology",
    "SRE": "Sempra",
    "NOW": "ServiceNow",
    "SHW": "Sherwin-Williams",
    "SPG": "Simon Property Group",
    "SWKS": "Skyworks Solutions",
    "SJM": "J.M. Smucker Company",
    "SW": "Smurfit Westrock",
    "SNA": "Snap-on",
    "SOLV": "Solventum",
    "SO": "Southern Company",
    "LUV": "Southwest Airlines",
    "SWK": "Stanley Black & Decker",
    "SBUX": "Starbucks",
    "STT": "State Street Corporation",
    "STLD": "Steel Dynamics",
    "STE": "Steris",
    "SYK": "Stryker Corporation",
    "SMCI": "Supermicro",
    "SYF": "Synchrony Financial",
    "SNPS": "Synopsys",
    "SYY": "Sysco",
    "TMUS": "T-Mobile US",
    "TROW": "T. Rowe Price",
    "TTWO": "Take-Two Interactive",
    "TPR": "Tapestry Inc.",
    "TRGP": "Targa Resources",
    "TGT": "Target Corporation",
    "TEL": "TE Connectivity",
    "TDY": "Teledyne Technologies",
    "TER": "Teradyne",
    "TSLA": "Tesla Inc.",
    "TXN": "Texas Instruments",
    "TPL": "Texas Pacific Land Corporation",
    "TXT": "Textron",
    "TMO": "Thermo Fisher Scientific",
    "TJX": "TJX Companies",
    "TKO": "TKO Group Holdings",
    "TTD": "Trade Desk",
    "TSCO": "Tractor Supply",
    "TT": "Trane Technologies",
    "TDG": "TransDigm Group",
    "TRV": "Travelers Companies",
    "TRMB": "Trimble Inc.",
    "TFC": "Truist Financial",
    "TYL": "Tyler Technologies",
    "TSN": "Tyson Foods",
    "USB": "U.S. Bancorp",
    "UBER": "Uber",
    "UDR": "UDR Inc.",
    "ULTA": "Ulta Beauty",
    "UNP": "Union Pacific Corporation",
    "UAL": "United Airlines Holdings",
    "UPS": "United Parcel Service",
    "URI": "United Rentals",
    "UNH": "UnitedHealth Group",
    "UHS": "Universal Health Services",
    "VLO": "Valero Energy",
    "VEEV": "Veeva Systems",
    "VTR": "Ventas",
    "VLTO": "Veralto",
    "VRSN": "Verisign",
    "VRSK": "Verisk Analytics",
    "VZ": "Verizon",
    "VRTX": "Vertex Pharmaceuticals",
    "VRT": "Vertiv",
    "VTRS": "Viatris",
    "VICI": "Vici Properties",
    "V": "Visa Inc.",
    "VST": "Vistra Corp.",
    "VMC": "Vulcan Materials Company",
    "WRB": "W.R. Berkley Corporation",
    "GWW": "W.W. Grainger",
    "WAB": "Wabtec",
    "WMT": "Walmart",
    "DIS": "Walt Disney Company",
    "WBD": "Warner Bros. Discovery",
    "WM": "Waste Management",
    "WAT": "Waters Corporation",
    "WEC": "WEC Energy Group",
    "WFC": "Wells Fargo",
    "WELL": "Welltower",
    "WST": "West Pharmaceutical Services",
    "WDC": "Western Digital",
    "WY": "Weyerhaeuser",
    "WSM": "Williams-Sonoma Inc.",
    "WMB": "Williams Companies",
    "WTW": "Willis Towers Watson",
    "WDAY": "Workday Inc.",
    "WYNN": "Wynn Resorts",
    "XEL": "Xcel Energy",
    "XYL": "Xylem Inc.",
    "YUM": "Yum! Brands",
    "ZBRA": "Zebra Technologies",
    "ZBH": "Zimmer Biomet",
    "ZTS": "Zoetis",
}
NASDAQ100_LIST = [
    "ADBE", "ADP", "AMD", "ABNB", "ALNY", "GOOGL", "GOOG", "AMZN", "AEP", "AMGN", "ADI", "AAPL", "AMAT", "APP", "ARM", "ASML", "TEAM", "ADSK", "AXON", "BKR",
    "BKNG", "AVGO", "CDNS", "CHTR", "CTAS", "CSCO", "CCEP", "CTSH", "CMCSA", "CEG", "CPRT", "CSGP", "COST", "CRWD", "CSX", "DDOG", "DXCM", "FANG", "DASH", "EA",
    "EXC", "FAST", "FER", "FTNT", "GEHC", "GILD", "HON", "IDXX", "INSM", "INTC", "INTU", "ISRG", "KDP", "KLAC", "KHC", "LRCX", "LIN", "MAR", "MRVL", "MELI",
    "META", "MCHP", "MU", "MSFT", "MSTR", "MDLZ", "MPWR", "MNST", "NFLX", "NVDA", "NXPI", "ODFL", "ORLY", "PCAR", "PLTR", "PANW", "PAYX", "PYPL", "PDD", "PEP",
    "QCOM", "REGN", "ROP", "ROST", "STX", "SHOP", "SBUX", "SNPS", "TTWO", "TSLA", "TXN", "TRI", "TMUS", "VRSK", "VRTX", "WMT", "WBD", "WDC", "WDAY", "XEL",
    "ZS",
]
SOX_LIST = [
    "AMD", "ADI", "AMAT", "ARM", "ASML", "ALAB", "AVGO", "COHR", "CRDO", "ENTG", "GFS", "INTC", "KLAC", "LRCX", "MTSI", "MRVL", "MCHP", "MU", "MPWR", "NVDA",
    "NXPI", "ON", "QCOM", "QRVO", "SWKS", "TSM", "TER", "LSCC", "RMBS", "ACLS",
]
MY_LIST_DEFAULT = [
    "AXTI", "LITE", "COHR", "RCAT", "LWLG", "UMC", "AMKR", "AEHR", "ON", "SMR", "IREN", "HIMX", "TSEM", "CRDO", "PLTR", "BABA", "HOOD", "ALAB", "NVDA", "MU",
    "FTNT", "AEX", "OXY", "MRVL", "QCOM", "XYZ", "RKLB", "FN", "ORCL", "AVGO", "BE", "CRWV", "AMD", "SHOP", "VZ", "OWL", "TER", "GOOGL", "SMCI", "QBTS",
    "VRT", "TSM", "SNDK", "ONDS", "RCAT", "NBIS", "POET", "TSEM", "GLW", "DELL", "SPCX", "ON", "SMTC",
]
# 選股型指定組合（S編號）：2023-10～2026-09 美股三年回測（全美股、股價≥10美元、成交金額≥1000萬美元，分六段），三年依日 t 值都 ≥2、六個半年至少五個為正的組合
# （2026-09-30 改版；舊版 S1～S7 夜星類三年都沒有選股效果，夜星改列高標股 M）
STOCK_PICK_COMBOS = [
    ["近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["近20日強於大盤≥10%", "中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)", "布林通道收窄(寬度近半年最低20%)"],
    ["量能斜率轉弱(近5日均量<近10日均量20%以上)", "中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["近20日強於大盤≥10%", "大盤站上20日均線", "創52週新高"],

    # 2026-10-22 新增（全美股2000-B 三年六段：三年依日 t 都≥3、六個半年都為正；扣掉現有 S 命中後仍有超額）
    ["高特有波動(年化≥60%)", "近1季財報EPS大幅優於預期(≥10%)", "漲時量≥跌時量1.5倍(近20日)"],
    ["高Beta(>1.5)", "布林通道高檔(≥80%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["所屬類股近6個月弱於大盤", "近1季財報EPS優於預期", "中期強勢(12-1月勝大盤≥20%)"],
    # 2026-11-03 新增 S9（營運雙優＋高Beta：前兩批股票各自三年依日 t 都≥3.8；2026-11-04 第三批新股票 +0.88%、2024-11～2025-10 失效 → ⚠️ 進攻型，跌>10%約兩成；需勾「💎 財報品質」）
    ["毛利率年增≥2pp(最新季)", "近1季財報EPS大幅優於預期(≥10%)", "高Beta(>1.5)"],
]
STOCK_PICK_STATS = {
    "近1季財報EPS大幅優於預期(≥10%) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"10": {"n": 29516, "win": 55.6, "ret": 1.35, "ex": 0.81, "t": 16.0}, "20": {"n": 29516, "win": 56.3, "ret": 2.65, "ex": 1.36, "t": 18.35}},
    "近20日強於大盤≥10% ＋ 中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"10": {"n": 23286, "win": 53.4, "ret": 1.21, "ex": 0.79, "t": 12.11}, "20": {"n": 23286, "win": 54.2, "ret": 2.36, "ex": 1.49, "t": 15.93}},
    "近1季財報EPS大幅優於預期(≥10%) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 布林通道收窄(寬度近半年最低20%)": {"10": {"n": 18896, "win": 53.3, "ret": 1.07, "ex": 0.45, "t": 7.41}, "20": {"n": 18896, "win": 54.6, "ret": 2.23, "ex": 1.06, "t": 11.75}},
    "量能斜率轉弱(近5日均量<近10日均量20%以上) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"10": {"n": 7437, "win": 54.5, "ret": 1.2, "ex": 0.63, "t": 6.62}, "20": {"n": 7437, "win": 56.6, "ret": 2.47, "ex": 1.26, "t": 9.02}},
    "近20日強於大盤≥10% ＋ 大盤站上20日均線 ＋ 創52週新高": {"10": {"n": 17466, "win": 52.6, "ret": 0.74, "ex": 0.59, "t": 9.44}, "20": {"n": 17466, "win": 51.9, "ret": 1.38, "ex": 1.1, "t": 12.02}},

    "高特有波動(年化≥60%) ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 漲時量≥跌時量1.5倍(近20日)": {"10": {"n": 6481, "win": 54.8, "ret": 1.84, "ex": 1.28, "t": 5.59}, "20": {"n": 6481, "win": 55.3, "ret": 3.58, "ex": 2.49, "t": 9.25}},
    "高Beta(>1.5) ＋ 布林通道高檔(≥80%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"10": {"n": 12107, "win": 54.9, "ret": 1.78, "ex": 1.27, "t": 6.38}, "20": {"n": 12107, "win": 54.7, "ret": 2.92, "ex": 1.93, "t": 7.89}},
    "所屬類股近6個月弱於大盤 ＋ 近1季財報EPS優於預期 ＋ 中期強勢(12-1月勝大盤≥20%)": {"10": {"n": 38039, "win": 54.7, "ret": 1.3, "ex": 0.73, "t": 7.96}, "20": {"n": 38039, "win": 55.5, "ret": 2.66, "ex": 1.54, "t": 12.31}},
    "毛利率年增≥2pp(最新季) ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 高Beta(>1.5)": {"10": {"n": 14153, "win": 53.3, "ret": 1.35, "ex": 0.91, "t": 6.65}, "20": {"n": 14153, "win": 54.0, "ret": 2.8, "ex": 1.79, "t": 9.25}},
}
# 2026-09-27 美股回測（勝率榜5/10/20日＋飆股榜5/10/20日）中，指定組合的勝率／t值(同日調整)／飆股比例記錄值
# key＝條件依字元排序後以「 ＋ 」連接
COMBO_REF_STATS = {
    # ── 2026-10-05 三年六段回測（2023-10～2026-09，股價≥10、成交金額≥1000萬美元，約1660檔）：S1～S5 改為「中期強勢／財報優於預期／CMF資金流」系列，記錄值已更新 ──
    "大盤站上20日均線 ＋ 距52週高點≤5% ＋ 近3日向上跳空缺口": {"win": {"5": 52.7, "10": 54.3, "20": 53.7}, "t": {"5": 6.44, "10": 11.5, "20": 11.57}, "moon": {"10": 0.5, "20": 1.7}},
    "相對強弱為正(強於大盤) ＋ 近3日向上跳空缺口 ＋ 量能區間低檔(≤10百分位)": {"win": {"5": 54.4, "10": 54.7, "20": 55.7}, "t": {"5": 2.63, "10": 3.45, "20": 4.79}, "moon": {"10": 0.5, "20": 2.0}},
    "KDJ近3日內死亡交叉 ＋ 距52週高點≤5% ＋ 近3日向上跳空缺口": {"win": {"5": 52.6, "10": 52.7, "20": 54.2}, "t": {"5": 1.29, "10": 4.34, "20": 5.88}, "moon": {"10": 0.4, "20": 1.3}},
    "爆量(≥1.5倍均量) ＋ 距52週高點≤5% ＋ 近3日向上跳空缺口": {"win": {"5": 52.5, "10": 54.1, "20": 54.7}, "t": {"5": 0.38, "10": 3.4, "20": 5.27}, "moon": {"10": 1.0, "20": 2.5}},
    "大盤站上20日均線 ＋ 強勢突破盤 ＋ 距52週高點≤5%": {"win": {"5": 50.7, "10": 53.7, "20": 52.8}, "t": {"5": 2.85, "10": 10.29, "20": 10.64}, "moon": {"10": 0.5, "20": 1.7}},
    "夜星剛形成 ＋ 大盤跌破60日均線": {"win": {"5": 72.4, "10": 67.2, "20": 67.2}, "t": {"5": 2.54, "10": 2.86, "20": 4.26}, "moon": {"20": 17.2}},
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成 ＋ 大盤跌破60日均線": {"win": {"5": 59.1, "10": 54.8, "20": 61.3}, "t": {"5": 0.79, "10": 2.12, "20": 3.77}, "moon": {"10": 4.8, "20": 15.7}},
    "地量(≤0.5倍均量) ＋ 多方力道≥80 ＋ 量能區間高檔(≥90百分位)": {"win": {"5": 40.0, "10": 42.1, "20": 42.3}, "t": {"5": -4.31, "10": -4.37, "20": -3.68}, "moon": {"10": 7.0, "20": 12.1}},
    "KDJ近3日內黃金交叉 ＋ 大盤跌破60日均線 ＋ 近3日向上跳空缺口": {"win": {"5": 62.1, "10": 66.1, "20": 63.9}, "t": {"5": 7.76, "10": 9.62, "20": 10.81}, "moon": {"10": 1.7, "20": 4.7}},
    "KDJ近3日內死亡交叉 ＋ 地量(≤0.5倍均量) ＋ 量能區間低檔(≤10百分位)": {"win": {"20": 61.8}, "t": {"20": 3.48}},
    "KDJ近3日內死亡交叉 ＋ 型態成形中 ＋ 夜星剛形成": {"win": {"5": 65.5, "10": 60.2}, "t": {"5": 3.51, "10": 2.74}, "moon": {"20": 10.6}},
    "KDJ近3日內死亡交叉 ＋ 型態突破確認 ＋ 夜星剛形成": {"moon": {"10": 10.7, "20": 14.3}},
    "KDJ近3日內死亡交叉 ＋ 多方力道≥65 ＋ 夜星剛形成": {"moon": {"20": 13.6}},
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成": {"win": {"5": 64.6, "10": 60.5, "20": 63.3}, "t": {"5": 3.82, "10": 3.33, "20": 3.96}, "moon": {"20": 12.9}},
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成 ＋ 大盤站上20日均線": {"win": {"20": 62.4}, "t": {"20": 2.63}, "moon": {"20": 14.1}},
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成 ＋ 大盤站上60日均線": {"win": {"5": 61.0, "20": 63.8}, "t": {"5": 3.51, "20": 2.91}, "moon": {"20": 13.3}},
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成 ＋ 相對強弱為正(強於大盤)": {"win": {"5": 64.9, "20": 61.9}, "t": {"5": 3.17, "20": 3.63}, "moon": {"20": 15.5}},
    "KDJ近3日內黃金交叉 ＋ 夜星剛形成 ＋ 大盤站上20日均線": {"moon": {"20": 11.4}},
    "KDJ近3日內黃金交叉 ＋ 大盤跌破60日均線 ＋ 母子懷抱(低檔)剛形成": {"win": {"5": 68.2, "10": 72.8, "20": 63.6}, "t": {"5": 1.89, "10": 2.9, "20": 2.41}},
    "KDJ近3日內黃金交叉 ＋ 布林通道低檔(≤20%) ＋ 母子懷抱(高檔)剛形成": {"win": {"10": 76.9, "20": 75.4}, "t": {"10": 3.03, "20": 3.13}, "moon": {"20": 16.9}},
    "KDJ近3日內黃金交叉 ＋ 母子懷抱(高檔)剛形成": {"win": {"10": 64.2, "20": 61.5}, "t": {"10": 3.64, "20": 2.91}},
    "K線橫盤的突破剛形成 ＋ 大盤站上20日均線 ＋ 突破飆股大量黑K最高點剛形成": {"win": {"20": 60.4}, "t": {"20": 1.38}},
    "K線橫盤的突破剛形成 ＋ 大盤跌破20日均線 ＋ 突破ABC修正下降切線剛形成": {"win": {"5": 60.7, "10": 62.5, "20": 67.9}, "t": {"5": 1.15, "10": 1.4, "20": 1.6}},
    "K線橫盤的突破剛形成 ＋ 大盤跌破60日均線 ＋ 相對強弱為負(弱於大盤)": {"win": {"20": 72.8}, "t": {"20": 0.87}},
    "MACD近3日內黃金交叉 ＋ 多方力道≥80 ＋ 突破ABC修正下降切線剛形成": {"win": {"20": 74.1}, "t": {"20": 1.98}},
    "N字底剛形成 ＋ 多方力道≥65 ＋ 爆量(≥1.5倍均量)": {"win": {"10": 60.2, "20": 60.8}, "t": {"10": 1.92, "20": 3.42}},
    "N字底剛形成 ＋ 爆量(≥1.5倍均量) ＋ 相對強弱為正(強於大盤)": {"win": {"20": 61.3}, "t": {"20": 3.35}},
    "型態成形中 ＋ 夜星剛形成 ＋ 大盤站上60日均線": {"win": {"5": 61.2, "10": 60.2}, "t": {"5": 3.67, "10": 3.01}, "moon": {"20": 11.7}},
    "型態成形中 ＋ 夜星剛形成 ＋ 大盤跌破20日均線": {"win": {"5": 73.4, "10": 70.3, "20": 67.2}, "t": {"5": 3.74, "10": 3.28, "20": 2.71}, "moon": {"20": 14.1}},
    "型態成形中 ＋ 夜星剛形成 ＋ 大盤跌破60日均線": {"moon": {"20": 15.4}},
    "型態成形中 ＋ 夜星剛形成 ＋ 爆量(≥1.5倍均量)": {"moon": {"20": 13.2}},
    "型態突破確認 ＋ 夜星剛形成 ＋ 大盤站上60日均線": {"moon": {"10": 11.1, "20": 14.8}},
    "多方力道≥65 ＋ 爆量(≥2倍均量) ＋ 突破ABC修正下降切線剛形成": {"win": {"10": 61.6}, "t": {"10": 1.08}},
    "多方力道≥80 ＋ 爆量(≥1.5倍均量) ＋ 突破ABC修正下降切線剛形成": {"win": {"20": 63.0}, "t": {"20": 1.21}},
    "多方力道≥80 ＋ 爆量(≥2倍均量) ＋ 突破飆股大量黑K最高點剛形成": {"win": {"20": 64.5}, "t": {"20": 2.11}},
    "夜星剛形成": {"win": {"5": 64.0, "10": 61.5, "20": 62.0}, "t": {"5": 4.8, "10": 4.14, "20": 4.48}, "moon": {"20": 13.5}},
    "夜星剛形成 ＋ 大盤站上20日均線": {"moon": {"20": 11.4}},
    "夜星剛形成 ＋ 大盤站上20日均線 ＋ 大盤站上60日均線": {"moon": {"20": 11.6}},
    "夜星剛形成 ＋ 大盤站上20日均線 ＋ 相對強弱為正(強於大盤)": {"moon": {"20": 13.9}},
    "夜星剛形成 ＋ 大盤站上60日均線": {"win": {"5": 60.6}, "t": {"5": 4.17}, "moon": {"20": 12.0}},
    "夜星剛形成 ＋ 大盤站上60日均線 ＋ 相對強弱為正(強於大盤)": {"moon": {"20": 14.0}},
    "夜星剛形成 ＋ 大盤跌破20日均線": {"win": {"5": 70.9, "10": 66.3, "20": 66.3}, "t": {"5": 3.72, "10": 3.62, "20": 3.8}, "moon": {"20": 16.3}},
    "夜星剛形成 ＋ 大盤跌破20日均線 ＋ 大盤跌破60日均線": {"win": {"5": 73.2, "10": 67.9, "20": 67.9}, "t": {"5": 2.58, "10": 3.01, "20": 4.27}, "moon": {"20": 17.9}},
    "夜星剛形成 ＋ 爆量(≥1.5倍均量)": {"moon": {"20": 13.0}},
    "夜星剛形成 ＋ 相對強弱為正(強於大盤)": {"win": {"5": 63.3, "10": 60.4, "20": 60.4}, "t": {"5": 4.12, "10": 3.58, "20": 3.91}, "moon": {"20": 15.8}},
    "夜星剛形成 ＋ 相對強弱為負(弱於大盤)": {"win": {"5": 65.6, "10": 63.9, "20": 65.6}, "t": {"5": 2.52, "10": 2.07, "20": 2.2}},
    "大盤站上20日均線 ＋ 大盤跌破60日均線 ＋ 爆量(≥2倍均量)": {"win": {"10": 61.8, "20": 74.3}, "t": {"10": 2.68, "20": 2.54}},
    "大盤站上20日均線 ＋ 大盤跌破60日均線 ＋ 突破ABC修正下降切線剛形成": {"win": {"20": 67.8}, "t": {"20": 0.97}},
    "大盤站上60日均線 ＋ 布林通道低檔(≤20%) ＋ 母子懷抱(高檔)剛形成": {"win": {"5": 69.2, "10": 61.5, "20": 61.5}, "t": {"5": 2.34, "10": 1.06, "20": 1.86}},
    "大盤跌破20日均線 ＋ 大盤跌破60日均線 ＋ 突破飆股大量黑K最高點剛形成": {"win": {"10": 67.5}, "t": {"10": 0.81}},
    "大盤跌破60日均線 ＋ 母子懷抱(低檔)剛形成 ＋ 相對強弱為正(強於大盤)": {"win": {"10": 65.9, "20": 64.5}, "t": {"10": 1.78, "20": 2.68}},
    "大盤跌破60日均線 ＋ 相對強弱為正(強於大盤) ＋ 突破飆股大量黑K最高點剛形成": {"win": {"10": 66.4}, "t": {"10": 0.93}},
    "布林通道低檔(≤20%) ＋ 爆量(≥1.5倍均量) ＋ 相對強弱為正(強於大盤)": {"win": {"5": 68.9, "10": 68.1, "20": 69.7}, "t": {"5": 2.76, "10": 2.52, "20": -0.0}},
    "布林通道低檔(≤20%) ＋ 爆量(≥2倍均量) ＋ 相對強弱為正(強於大盤)": {"win": {"5": 65.2, "10": 64.8, "20": 68.4}, "t": {"5": 1.73, "10": 1.32, "20": -1.08}},
    "布林通道收窄(寬度近半年最低20%) ＋ 近1季乖離度為負(股價超前營收) ＋ 近3日向上跳空缺口": {"win": {"5": 54.5, "10": 55.0, "20": 56.1}, "t": {"5": 4.84, "10": 6.38, "20": 5.84}, "moon": {"10": 0.5, "20": 1.6}},
    "布林通道收窄(寬度近半年最低20%) ＋ 近1季均價YoY為正 ＋ 近3日向上跳空缺口": {"win": {"5": 54.4, "10": 54.9, "20": 56.4}, "t": {"5": 5.28, "10": 6.19, "20": 6.63}, "moon": {"10": 0.5, "20": 1.7}},
    "KDJ近3日內黃金交叉 ＋ 布林通道收窄(寬度近半年最低20%) ＋ 近3日向上跳空缺口": {"win": {"5": 54.7, "10": 55.1, "20": 55.4}, "t": {"5": 4.95, "10": 4.53, "20": 5.13}, "moon": {"10": 0.6, "20": 2.0}},
    "布林通道收窄(寬度近半年最低20%) ＋ 近3日向上跳空缺口": {"win": {"5": 53.8, "10": 54.1, "20": 55.6}, "t": {"5": 4.33, "10": 4.89, "20": 6.56}, "moon": {"10": 0.6, "20": 1.9}},
    "多方力道≥65 ＋ 距52週高點≤5% ＋ 近3日向上跳空缺口": {"win": {"5": 52.1, "10": 53.5, "20": 53.1}, "t": {"5": 3.76, "10": 6.05, "20": 8.04}, "moon": {"10": 0.5, "20": 1.5}},
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 近1季財報EPS大幅優於預期(≥10%)": {"win": {"5": 54.5, "10": 55.6, "20": 56.3}, "t": {"5": 12.28, "10": 16.0, "20": 18.35}, "moon": {"10": 1.6, "20": 4.6}},
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 近20日強於大盤≥10%": {"win": {"5": 53.5, "10": 53.4, "20": 54.2}, "t": {"5": 8.44, "10": 12.11, "20": 15.93}, "moon": {"10": 2.5, "20": 6.2}},
    "中期強勢(12-1月勝大盤≥20%) ＋ 布林通道收窄(寬度近半年最低20%) ＋ 近1季財報EPS大幅優於預期(≥10%)": {"win": {"5": 53.0, "10": 53.3, "20": 54.6}, "t": {"5": 6.22, "10": 7.41, "20": 11.75}, "moon": {"10": 1.3, "20": 3.7}},
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 量能斜率轉弱(近5日均量<近10日均量20%以上)": {"win": {"5": 53.7, "10": 54.5, "20": 56.6}, "t": {"5": 4.35, "10": 6.62, "20": 9.02}, "moon": {"10": 1.3, "20": 3.5}},
    "創52週新高 ＋ 大盤站上20日均線 ＋ 近20日強於大盤≥10%": {"win": {"5": 50.6, "10": 52.6, "20": 51.9}, "t": {"5": 2.25, "10": 9.44, "20": 12.02}, "moon": {"10": 1.2, "20": 3.7}},

}
# 高勝率指定組合（#編號）與歷史勝率記錄（2026-09-21 美股回測）
PINNED_COMBOS = [
    ["相對強弱為負(弱於大盤)", "近1季均價YoY為正", "夜星剛形成"],
    ["爆量(≥2倍均量)", "大盤站上20日均線", "大盤跌破60日均線"],
    ["大盤跌破60日均線", "型態剛形成(剛突破)", "夜星剛形成"],
    ["大盤跌破60日均線", "夜星剛形成"],
    ["大盤跌破60日均線", "型態成形中", "夜星剛形成"],
    ["大盤跌破60日均線", "型態突破確認", "夜星剛形成"],
    ["KDJ近3日內死亡交叉", "近1季均價YoY為正", "夜星剛形成"],
    ["大盤跌破20日均線", "大盤跌破60日均線", "夜星剛形成"],
    ["KDJ近3日內黃金交叉", "大盤跌破60日均線", "母子懷抱(低檔)剛形成"],
    ["相對強弱為正(強於大盤)", "大盤跌破60日均線", "突破飆股大量黑K最高點剛形成"],
    ["相對強弱為負(弱於大盤)", "型態剛形成(剛突破)", "夜星剛形成"],
    ["相對強弱為負(弱於大盤)", "型態成形中", "夜星剛形成"],
    ["相對強弱為負(弱於大盤)", "型態突破確認", "夜星剛形成"],
    ["相對強弱為負(弱於大盤)", "夜星剛形成"],
    ["大盤跌破20日均線", "大盤跌破60日均線", "突破飆股大量黑K最高點剛形成"],
    ["近1季乖離度為負(股價超前營收)", "近1季均價YoY為正", "夜星剛形成"],
    ["大盤跌破60日均線", "型態突破確認", "突破飆股大量黑K最高點剛形成"],
    ["大盤站上20日均線", "大盤跌破60日均線", "突破ABC修正下降切線剛形成"],
    ["近1季乖離度為正(營收優於股價)", "近1季均價YoY為正", "複式頭肩底剛形成"],
    ["大盤站上20日均線", "突破飆股大量黑K最高點剛形成", "K線橫盤的突破剛形成"],
    ["布林通道低檔(≤20%)", "相對強弱為正(強於大盤)", "爆量(≥1.5倍均量)"],
]
PINNED_COMBO_WINRATES = {
    "相對強弱為負(弱於大盤) ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"5": 79.2, "10": 79.2, "20": 71.7},
    "爆量(≥2倍均量) ＋ 大盤站上20日均線 ＋ 大盤跌破60日均線": {"20": 78.4},
    "大盤跌破60日均線 ＋ 型態剛形成(剛突破) ＋ 夜星剛形成": {"5": 71.7, "10": 77.4},
    "大盤跌破60日均線 ＋ 夜星剛形成": {"5": 71.7, "10": 77.4},
    "大盤跌破60日均線 ＋ 型態成形中 ＋ 夜星剛形成": {"5": 71.7, "10": 77.4},
    "大盤跌破60日均線 ＋ 型態突破確認 ＋ 夜星剛形成": {"5": 71.7, "10": 77.4},
    "KDJ近3日內死亡交叉 ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"10": 77.4},
    "大盤跌破20日均線 ＋ 大盤跌破60日均線 ＋ 夜星剛形成": {"5": 70.6, "10": 76.5},
    "KDJ近3日內黃金交叉 ＋ 大盤跌破60日均線 ＋ 母子懷抱(低檔)剛形成": {"10": 76.5},
    "相對強弱為正(強於大盤) ＋ 大盤跌破60日均線 ＋ 突破飆股大量黑K最高點剛形成": {"10": 75.5},
    "布林通道低檔(≤20%) ＋ 相對強弱為正(強於大盤) ＋ 爆量(≥2倍均量)": {"5": 75},
    "大盤跌破20日均線 ＋ 型態剛形成(剛突破) ＋ 夜星剛形成": {"5": 70.1, "10": 74.6},
    "大盤跌破20日均線 ＋ 型態突破確認 ＋ 夜星剛形成": {"5": 70.1, "10": 74.6},
    "大盤跌破20日均線 ＋ 型態成形中 ＋ 夜星剛形成": {"5": 70.1, "10": 74.6},
    "大盤跌破20日均線 ＋ 夜星剛形成": {"5": 70.1, "10": 74.6},
    "相對強弱為正(強於大盤) ＋ 大盤跌破60日均線 ＋ 母子懷抱(低檔)剛形成": {"20": 74.5},
    "相對強弱為負(弱於大盤) ＋ 型態剛形成(剛突破) ＋ 夜星剛形成": {"5": 72.9, "10": 74.3, "20": 72.9},
    "相對強弱為負(弱於大盤) ＋ 型態成形中 ＋ 夜星剛形成": {"5": 72.9, "10": 74.3, "20": 72.9},
    "相對強弱為負(弱於大盤) ＋ 型態突破確認 ＋ 夜星剛形成": {"5": 72.9, "10": 74.3, "20": 72.9},
    "相對強弱為負(弱於大盤) ＋ 夜星剛形成": {"5": 72.9, "10": 74.3, "20": 72.9},
    "大盤跌破20日均線 ＋ 大盤跌破60日均線 ＋ 突破飆股大量黑K最高點剛形成": {"10": 74.1},
    "近1季乖離度為負(股價超前營收) ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"10": 73.7},
    "大盤跌破60日均線 ＋ 型態突破確認 ＋ 突破飆股大量黑K最高點剛形成": {"10": 73.7},
    "多方力道≥80 ＋ 相對強弱為負(弱於大盤) ＋ 近1季乖離度為正(營收優於股價)": {"20": 73.2},
    "大盤站上20日均線 ＋ 大盤跌破60日均線 ＋ 突破ABC修正下降切線剛形成": {"20": 72.6},
    "大盤站上60日均線 ＋ 型態剛形成(剛突破) ＋ 夜星剛形成": {"20": 72.6},
    "大盤站上60日均線 ＋ 夜星剛形成": {"20": 72.6},
    "大盤站上60日均線 ＋ 型態成形中 ＋ 夜星剛形成": {"20": 72.6},
    "大盤站上60日均線 ＋ 型態突破確認 ＋ 夜星剛形成": {"20": 72.6},
    "近1季乖離度為正(營收優於股價) ＋ 近1季均價YoY為正 ＋ 複式頭肩底剛形成": {"5": 72},
    "KDJ近3日內死亡交叉 ＋ 型態剛形成(剛突破) ＋ 夜星剛形成": {"20": 71.8},
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成": {"20": 71.8},
    "KDJ近3日內死亡交叉 ＋ 型態成形中 ＋ 夜星剛形成": {"20": 71.8},
    "KDJ近3日內死亡交叉 ＋ 型態突破確認 ＋ 夜星剛形成": {"20": 71.8},
    "大盤站上20日均線 ＋ 突破飆股大量黑K最高點剛形成 ＋ K線橫盤的突破剛形成": {"20": 71.4},
    "布林通道低檔(≤20%) ＋ 相對強弱為正(強於大盤) ＋ 爆量(≥1.5倍均量)": {"5": 71.2},
    "大盤站上20日均線 ＋ 夜星剛形成": {"20": 71.2},
    "相對強弱為負(弱於大盤) ＋ 大盤跌破60日均線 ＋ K線橫盤的突破剛形成": {"20": 71.2},
    "多方力道≥65 ＋ 強勢突破盤 ＋ 頭肩底剛形成": {"5": 70.9},
    "相對強弱為正(強於大盤) ＋ 大盤跌破20日均線 ＋ 複式頭肩底剛形成": {"5": 69.4},
    "大盤跌破20日均線 ＋ 複式頭肩底剛形成": {"5": 69.4},
    "KDJ近3日內黃金交叉 ＋ 大盤跌破60日均線 ＋ 近3日向上跳空缺口": {"5": 62.1, "10": 66.1, "20": 63.9},
}
# 高標股指定組合（M編號）與歷史飆股統計記錄
# 2026-11-09 移除 M34（多方力道≥80＋地量＋量能區間高檔）：Y／Z／2022空頭 合計20日內平均最大回撤 −20.7%、20日報酬 −6.1%（風險最高又沒報酬）
MOONSHOT_COMBOS = [
    ["爆量(≥1.5倍均量)", "近1季均價YoY為正", "夜星剛形成"],
    ["爆量(≥1.5倍均量)", "型態突破確認", "夜星剛形成"],
    ["爆量(≥1.5倍均量)", "夜星剛形成"],
    ["爆量(≥1.5倍均量)", "型態剛形成(剛突破)", "夜星剛形成"],
    ["爆量(≥1.5倍均量)", "型態成形中", "夜星剛形成"],
    ["布林通道低檔(≤20%)", "近1季均價YoY為正", "夜星剛形成"],
    ["相對強弱為正(強於大盤)", "大盤站上20日均線", "夜星剛形成"],
    ["布林通道低檔(≤20%)", "大盤跌破60日均線", "夜星剛形成"],
    ["KDJ近3日內死亡交叉", "近1季均價YoY為正", "夜星剛形成"],
    ["布林通道低檔(≤20%)", "大盤站上60日均線", "母子懷抱(高檔)剛形成"],
    ["KDJ近3日內黃金交叉", "大盤站上20日均線", "夜星剛形成"],
    ["布林通道低檔(≤20%)", "大盤跌破20日均線", "夜星剛形成"],
    ["KDJ近3日內死亡交叉", "近1季乖離度為負(股價超前營收)", "夜星剛形成"],
    ["布林通道低檔(≤20%)", "KDJ近3日內黃金交叉", "母子懷抱(高檔)剛形成"],
    ["大盤跌破60日均線", "近1季均價YoY為正", "夜星剛形成"],
    ["相對強弱為正(強於大盤)", "近1季乖離度為負(股價超前營收)", "夜星剛形成"],
    ["多方力道≥80", "MACD近3日內黃金交叉", "突破ABC修正下降切線剛形成"],
    ["爆量(≥1.5倍均量)", "大盤站上20日均線", "晨星剛形成"],
    ["多方力道≥65", "爆量(≥2倍均量)", "突破ABC修正下降切線剛形成"],
    ["多方力道≥80", "爆量(≥1.5倍均量)", "突破ABC修正下降切線剛形成"],
    ["爆量(≥1.5倍均量)", "近1季均價YoY為正", "晨星剛形成"],
    ["近1季乖離度為負(股價超前營收)", "突破ABC修正下降切線剛形成", "突破飆股大量黑K最高點剛形成"],
    ["爆量(≥1.5倍均量)", "大盤站上60日均線", "晨星剛形成"],
    ["近1季均價YoY為正", "突破ABC修正下降切線剛形成", "突破飆股大量黑K最高點剛形成"],
    ["強勢突破盤", "爆量(≥2倍均量)", "突破ABC修正下降切線剛形成"],
    ["爆量(≥2倍均量)", "近1季乖離度為正(營收優於股價)", "突破ABC修正下降切線剛形成"],
    ["多方力道≥80", "爆量(≥2倍均量)", "突破飆股大量黑K最高點剛形成"],
    ["多方力道≥65", "突破ABC修正下降切線剛形成", "突破飆股大量黑K最高點剛形成"],
    ["大盤跌破20日均線", "突破ABC修正下降切線剛形成", "K線橫盤的突破剛形成"],
    ["多方力道≥80", "回後買上漲全通過", "突破飆股大量黑K最高點剛形成"],
    ["爆量(≥2倍均量)", "圓弧底剛形成", "K線橫盤的突破剛形成"],
    # 2026-09-30 三年回測：20日飆股比例三段都 ≥2 倍基準。⚠️最後一組飆股比例高但平均報酬為負（勝率約42%），屬高風險彩券型
    ["大盤跌破60日均線", "夜星剛形成"],
    ["KDJ近3日內死亡交叉", "大盤跌破60日均線", "夜星剛形成"],
]
MOONSHOT_COMBO_STATS = {
    "爆量(≥1.5倍均量) ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"20": {"n": 20, "moonshotN": 6, "pct": 30, "avg": 50.8}},
    "爆量(≥1.5倍均量) ＋ 型態突破確認 ＋ 夜星剛形成": {"20": {"n": 25, "moonshotN": 6, "pct": 24, "avg": 50.8}},
    "爆量(≥1.5倍均量) ＋ 夜星剛形成": {"20": {"n": 25, "moonshotN": 6, "pct": 24, "avg": 50.8}},
    "爆量(≥1.5倍均量) ＋ 型態剛形成(剛突破) ＋ 夜星剛形成": {"20": {"n": 25, "moonshotN": 6, "pct": 24, "avg": 50.8}},
    "爆量(≥1.5倍均量) ＋ 型態成形中 ＋ 夜星剛形成": {"20": {"n": 25, "moonshotN": 6, "pct": 24, "avg": 50.8}},
    "布林通道低檔(≤20%) ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"20": {"n": 30, "moonshotN": 6, "pct": 20, "avg": 50.6}},
    "相對強弱為正(強於大盤) ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"10": {"n": 36, "moonshotN": 2, "pct": 5.6, "avg": 44.3}, "20": {"n": 36, "moonshotN": 7, "pct": 19.4, "avg": 40.5}},
    "相對強弱為正(強於大盤) ＋ 大盤站上20日均線 ＋ 夜星剛形成": {"10": {"n": 26, "moonshotN": 2, "pct": 7.7, "avg": 44.3}, "20": {"n": 26, "moonshotN": 5, "pct": 19.2, "avg": 42}},
    "布林通道低檔(≤20%) ＋ 大盤跌破60日均線 ＋ 夜星剛形成": {"20": {"n": 21, "moonshotN": 4, "pct": 19, "avg": 35.6}},
    "KDJ近3日內死亡交叉 ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"20": {"n": 53, "moonshotN": 10, "pct": 18.9, "avg": 47.7}},
    "布林通道低檔(≤20%) ＋ 大盤站上60日均線 ＋ 母子懷抱(高檔)剛形成": {"5": {"n": 22, "moonshotN": 1, "pct": 4.5, "avg": 57}, "20": {"n": 22, "moonshotN": 4, "pct": 18.2, "avg": 77.1}},
    "KDJ近3日內黃金交叉 ＋ 大盤站上20日均線 ＋ 夜星剛形成": {"20": {"n": 23, "moonshotN": 4, "pct": 17.4, "avg": 44.7}},
    "布林通道低檔(≤20%) ＋ 大盤跌破20日均線 ＋ 夜星剛形成": {"20": {"n": 29, "moonshotN": 5, "pct": 17.2, "avg": 54.4}},
    "KDJ近3日內死亡交叉 ＋ 近1季乖離度為負(股價超前營收) ＋ 夜星剛形成": {"20": {"n": 47, "moonshotN": 8, "pct": 17, "avg": 51.7}},
    "KDJ近3日內死亡交叉 ＋ 相對強弱為正(強於大盤) ＋ 夜星剛形成": {"20": {"n": 36, "moonshotN": 6, "pct": 16.7, "avg": 41.8}},
    "KDJ近3日內死亡交叉 ＋ 大盤站上20日均線 ＋ 夜星剛形成": {"20": {"n": 36, "moonshotN": 6, "pct": 16.7, "avg": 40.5}},
    "布林通道低檔(≤20%) ＋ KDJ近3日內黃金交叉 ＋ 母子懷抱(高檔)剛形成": {"20": {"n": 24, "moonshotN": 4, "pct": 16.7, "avg": 54.6}},
    "大盤跌破60日均線 ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"20": {"n": 37, "moonshotN": 6, "pct": 16.2, "avg": 35.8}},
    "相對強弱為正(強於大盤) ＋ 近1季乖離度為負(股價超前營收) ＋ 夜星剛形成": {"10": {"n": 31, "moonshotN": 2, "pct": 6.5, "avg": 44.3}, "20": {"n": 31, "moonshotN": 5, "pct": 16.1, "avg": 43.9}},
    "KDJ近3日內死亡交叉 ＋ 大盤站上60日均線 ＋ 夜星剛形成": {"20": {"n": 44, "moonshotN": 7, "pct": 15.9, "avg": 53.2}},
    "多方力道≥80 ＋ MACD近3日內黃金交叉 ＋ 突破ABC修正下降切線剛形成": {"5": {"n": 22, "moonshotN": 1, "pct": 4.5, "avg": 57.9}, "10": {"n": 22, "moonshotN": 2, "pct": 9.1, "avg": 33.4}},
    "爆量(≥1.5倍均量) ＋ 大盤站上20日均線 ＋ 晨星剛形成": {"10": {"n": 23, "moonshotN": 2, "pct": 8.7, "avg": 34}},
    "大盤站上20日均線 ＋ 近1季乖離度為負(股價超前營收) ＋ 夜星剛形成": {"10": {"n": 37, "moonshotN": 3, "pct": 8.1, "avg": 40.3}},
    "多方力道≥65 ＋ 爆量(≥2倍均量) ＋ 突破ABC修正下降切線剛形成": {"5": {"n": 39, "moonshotN": 3, "pct": 7.7, "avg": 40.5}},
    "多方力道≥80 ＋ 爆量(≥1.5倍均量) ＋ 突破ABC修正下降切線剛形成": {"5": {"n": 40, "moonshotN": 3, "pct": 7.5, "avg": 40.5}},
    "爆量(≥1.5倍均量) ＋ 近1季均價YoY為正 ＋ 晨星剛形成": {"10": {"n": 27, "moonshotN": 2, "pct": 7.4, "avg": 34}},
    "大盤站上20日均線 ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"10": {"n": 41, "moonshotN": 3, "pct": 7.3, "avg": 40.3}},
    "大盤站上60日均線 ＋ 近1季乖離度為負(股價超前營收) ＋ 夜星剛形成": {"10": {"n": 46, "moonshotN": 3, "pct": 6.5, "avg": 40.3}},
    "近1季乖離度為負(股價超前營收) ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 33, "moonshotN": 2, "pct": 6.1, "avg": 32.7}, "10": {"n": 33, "moonshotN": 2, "pct": 6.1, "avg": 34.7}},
    "爆量(≥1.5倍均量) ＋ 大盤站上60日均線 ＋ 晨星剛形成": {"10": {"n": 33, "moonshotN": 2, "pct": 6.1, "avg": 34}},
    "近1季均價YoY為正 ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 34, "moonshotN": 2, "pct": 5.9, "avg": 32.7}, "10": {"n": 34, "moonshotN": 2, "pct": 5.9, "avg": 34.7}},
    "大盤站上60日均線 ＋ 近1季均價YoY為正 ＋ 夜星剛形成": {"10": {"n": 52, "moonshotN": 3, "pct": 5.8, "avg": 40.3}},
    "相對強弱為正(強於大盤) ＋ 大盤站上60日均線 ＋ 夜星剛形成": {"10": {"n": 35, "moonshotN": 2, "pct": 5.7, "avg": 44.3}},
    "強勢突破盤 ＋ 爆量(≥2倍均量) ＋ 突破ABC修正下降切線剛形成": {"5": {"n": 54, "moonshotN": 3, "pct": 5.6, "avg": 40.5}},
    "爆量(≥1.5倍均量) ＋ 型態突破確認 ＋ 晨星剛形成": {"10": {"n": 36, "moonshotN": 2, "pct": 5.6, "avg": 34}},
    "爆量(≥1.5倍均量) ＋ 晨星剛形成": {"10": {"n": 36, "moonshotN": 2, "pct": 5.6, "avg": 34}},
    "爆量(≥1.5倍均量) ＋ 型態剛形成(剛突破) ＋ 晨星剛形成": {"10": {"n": 36, "moonshotN": 2, "pct": 5.6, "avg": 34}},
    "爆量(≥1.5倍均量) ＋ 型態成形中 ＋ 晨星剛形成": {"10": {"n": 36, "moonshotN": 2, "pct": 5.6, "avg": 34}},
    "大盤站上60日均線 ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 37, "moonshotN": 2, "pct": 5.4, "avg": 32.7}, "10": {"n": 37, "moonshotN": 2, "pct": 5.4, "avg": 34.7}},
    "大盤站上20日均線 ＋ 大盤站上60日均線 ＋ 夜星剛形成": {"10": {"n": 57, "moonshotN": 3, "pct": 5.3, "avg": 40.3}},
    "爆量(≥2倍均量) ＋ 近1季乖離度為正(營收優於股價) ＋ 突破ABC修正下降切線剛形成": {"5": {"n": 40, "moonshotN": 2, "pct": 5, "avg": 45.5}},
    "多方力道≥80 ＋ 爆量(≥2倍均量) ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 21, "moonshotN": 1, "pct": 4.8, "avg": 30.5}},
    "多方力道≥65 ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 21, "moonshotN": 1, "pct": 4.8, "avg": 30.5}},
    "相對強弱為正(強於大盤) ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 44, "moonshotN": 2, "pct": 4.5, "avg": 32.7}},
    "多方力道≥65 ＋ KDJ近3日內死亡交叉 ＋ 夜星剛形成": {"5": {"n": 22, "moonshotN": 1, "pct": 4.5, "avg": 34.3}},
    "型態成形中 ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 47, "moonshotN": 2, "pct": 4.3, "avg": 32.7}},
    "型態剛形成(剛突破) ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 47, "moonshotN": 2, "pct": 4.3, "avg": 32.7}},
    "大盤跌破20日均線 ＋ 突破ABC修正下降切線剛形成 ＋ K線橫盤的突破剛形成": {"5": {"n": 23, "moonshotN": 1, "pct": 4.3, "avg": 34.9}},
    "多方力道≥80 ＋ 回後買上漲全通過 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 23, "moonshotN": 1, "pct": 4.3, "avg": 30.5}},
    "爆量(≥2倍均量) ＋ 圓弧底剛形成 ＋ K線橫盤的突破剛形成": {"5": {"n": 23, "moonshotN": 1, "pct": 4.3, "avg": 30.9}},
    "型態突破確認 ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 47, "moonshotN": 2, "pct": 4.3, "avg": 32.7}},
    "突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": {"5": {"n": 47, "moonshotN": 2, "pct": 4.3, "avg": 32.7}},
    "大盤跌破60日均線 ＋ 夜星剛形成": {"10": {"n": 350, "moonshotN": 19, "pct": 5.4, "avg": 42.6}, "20": {"n": 350, "moonshotN": 51, "pct": 14.6, "avg": 49.2}},
    "KDJ近3日內死亡交叉 ＋ 大盤跌破60日均線 ＋ 夜星剛形成": {"10": {"n": 230, "moonshotN": 11, "pct": 4.8, "avg": 44.2}, "20": {"n": 230, "moonshotN": 36, "pct": 15.7, "avg": 50.9}},
    "多方力道≥80 ＋ 地量(≤0.5倍均量) ＋ 量能區間高檔(≥90百分位)": {"10": {"n": 527, "moonshotN": 37, "pct": 7.0, "avg": 95.7}, "20": {"n": 527, "moonshotN": 64, "pct": 12.1, "avg": 70.2}},
}



# ── 回測自動入選組合（2026-10-05 三年六段回測，美股 2023-10～2026-09）──
# W＝回測高勝率：5/10/20日任一天期勝率>60% 且 t值(同日調整)>2（樣本數≥100）；依最高 t 值排序
# F＝回測飆股：10/20日飆股(漲幅>30%)比例>10% 且飆股次數≥10；依最高飆股比例排序
# 已在 S／#／M 清單裡的組合不重複列入
BT_WIN_COMBOS = [
    ["大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)"],
    ["大盤跌破60日均線", "近1季財報EPS優於預期", "中期強勢(12-1月勝大盤≥20%)"],
    ["布林通道低檔(≤20%)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["近1季財報EPS優於預期", "中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["大盤跌破20日均線", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["布林通道低檔(≤20%)", "大盤跌破20日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["相對強弱為負(弱於大盤)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)"],
    ["量能區間高檔(≥90百分位)", "大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)"],
    ["相對強弱為負(弱於大盤)", "大盤跌破20日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)", "近5日跌幅≥8%(短線超跌)"],
    ["相對強弱為正(強於大盤)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["量能區間高檔(≥90百分位)", "大盤跌破60日均線", "近1季財報EPS優於預期"],
    ["大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)", "半年強勢(6-1月勝大盤≥10%)"],
    ["相對強弱為負(弱於大盤)", "大盤跌破20日均線", "近1季財報EPS大幅優於預期(≥10%)"],
    ["大盤跌破20日均線", "大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)"],
    ["大盤跌破60日均線", "近1季財報EPS低於預期", "中期強勢(12-1月勝大盤≥20%)"],
    ["量能區間高檔(≥90百分位)", "中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["多方力道≥80", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["大盤跌破20日均線", "近1季財報EPS低於預期", "中期強勢(12-1月勝大盤≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)"],
    ["大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)", "半年強勢(6-1月勝大盤≥10%)"],
    ["相對強弱為負(弱於大盤)", "量能區間高檔(≥90百分位)", "大盤跌破60日均線"],
    ["大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)", "連續放量(近3日均量≥1.5倍前20日均量)"],
    ["多方力道≥80", "近20日財報跳空上漲", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["大盤跌破20日均線", "中期強勢(12-1月勝大盤≥20%)", "近5日跌幅≥8%(短線超跌)"],
    ["布林通道低檔(≤20%)", "近1季財報EPS優於預期", "中期強勢(12-1月勝大盤≥20%)"],
    ["近20日財報跳空上漲", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "近1季財報EPS大幅優於預期(≥10%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["量能區間高檔(≥90百分位)", "半年強勢(6-1月勝大盤≥10%)", "近5日跌幅≥8%(短線超跌)"],
    ["布林通道低檔(≤20%)", "相對強弱為負(弱於大盤)", "中期強勢(12-1月勝大盤≥20%)"],
    ["多方力道≥80", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["布林通道低檔(≤20%)", "大盤跌破20日均線", "半年強勢(6-1月勝大盤≥10%)"],
    ["近20日強於大盤≥10%", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["相對強弱為負(弱於大盤)", "大盤跌破60日均線", "近1季財報EPS大幅優於預期(≥10%)"],
    ["布林通道低檔(≤20%)", "中期強勢(12-1月勝大盤≥20%)"],
    ["近20日財報跳空上漲", "距52週高點≤5%", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["布林通道低檔(≤20%)", "量能斜率轉強(近5日均量>近10日均量20%以上)", "中期強勢(12-1月勝大盤≥20%)"],
    ["大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)", "NR7窄幅日(近7日振幅最小)"],
    ["大盤跌破20日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "大盤跌破20日均線", "近1季財報EPS大幅優於預期(≥10%)"],
    ["布林通道低檔(≤20%)", "中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)"],
    ["量能區間高檔(≥90百分位)", "大盤跌破60日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "大盤跌破20日均線", "中期強勢(12-1月勝大盤≥20%)"],
    ["大盤跌破60日均線", "近1季財報EPS低於預期", "近5日跌幅≥8%(短線超跌)"],
    ["布林通道低檔(≤20%)", "中期強勢(12-1月勝大盤≥20%)", "半年強勢(6-1月勝大盤≥10%)"],

]
BT_WIN_STATS = {
    "大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 38347, "win": 58.0, "ex": 0.51, "t": 17.31}, "10": {"n": 38347, "win": 61.8, "ex": 1.01, "t": 23.74}, "20": {"n": 38347, "win": 60.8, "ex": 1.74, "t": 28.83}},
    "大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 17159, "win": 58.9, "ex": 0.65, "t": 14.13}, "10": {"n": 17159, "win": 62.8, "ex": 1.25, "t": 18.82}, "20": {"n": 17159, "win": 62.3, "ex": 2.25, "t": 23.91}},
    "大盤跌破60日均線 ＋ 近1季財報EPS優於預期 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 27783, "win": 58.8, "ex": 0.57, "t": 16.68}, "10": {"n": 27783, "win": 62.8, "ex": 1.09, "t": 22.43}, "20": {"n": 27783, "win": 61.8, "ex": 1.85, "t": 26.73}},
    "布林通道低檔(≤20%) ＋ 大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 11961, "win": 58.5, "ex": 0.89, "t": 17.32}, "10": {"n": 11961, "win": 64.7, "ex": 1.8, "t": 24.9}, "20": {"n": 11961, "win": 62.8, "ex": 2.06, "t": 20.54}},
    "近1季財報EPS優於預期 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"5": {"n": 45121, "win": 53.8, "ex": 0.33, "t": 12.15}, "10": {"n": 45121, "win": 55.0, "ex": 0.65, "t": 16.8}, "20": {"n": 45121, "win": 56.2, "ex": 1.09, "t": 19.38}},
    "大盤跌破20日均線 ＋ 大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 33732, "win": 57.4, "ex": 0.53, "t": 17.01}, "10": {"n": 33732, "win": 61.7, "ex": 1.06, "t": 23.77}, "20": {"n": 33732, "win": 60.2, "ex": 1.69, "t": 26.39}},
    "布林通道低檔(≤20%) ＋ 大盤跌破20日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 16957, "win": 57.3, "ex": 0.72, "t": 16.45}, "10": {"n": 16957, "win": 61.3, "ex": 1.38, "t": 22.22}, "20": {"n": 16957, "win": 61.7, "ex": 1.96, "t": 22.18}},
    "相對強弱為負(弱於大盤) ＋ 大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 21120, "win": 58.4, "ex": 0.66, "t": 16.69}, "10": {"n": 21120, "win": 63.0, "ex": 1.37, "t": 24.58}, "20": {"n": 21120, "win": 60.8, "ex": 1.73, "t": 22.15}},
    "中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"5": {"n": 59747, "win": 53.2, "ex": 0.26, "t": 10.98}, "10": {"n": 59747, "win": 54.2, "ex": 0.56, "t": 16.25}, "20": {"n": 59747, "win": 55.2, "ex": 0.97, "t": 19.28}},
    "大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": {"5": {"n": 55699, "win": 56.9, "ex": 0.11, "t": 4.91}, "10": {"n": 55699, "win": 60.2, "ex": 0.24, "t": 7.41}, "20": {"n": 55699, "win": 59.7, "ex": 0.55, "t": 11.97}},
    "量能區間高檔(≥90百分位) ＋ 大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": {"5": {"n": 9549, "win": 57.2, "ex": 0.4, "t": 6.76}, "10": {"n": 9549, "win": 61.7, "ex": 0.81, "t": 10.3}, "20": {"n": 9549, "win": 60.8, "ex": 1.11, "t": 10.21}},
    "相對強弱為負(弱於大盤) ＋ 大盤跌破20日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 29210, "win": 57.1, "ex": 0.59, "t": 17.34}, "10": {"n": 29210, "win": 60.4, "ex": 1.22, "t": 24.98}, "20": {"n": 29210, "win": 59.3, "ex": 1.63, "t": 23.67}},
    "大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 近5日跌幅≥8%(短線超跌)": {"5": {"n": 5010, "win": 59.3, "ex": 1.56, "t": 16.21}, "10": {"n": 5010, "win": 65.6, "ex": 2.83, "t": 21.05}, "20": {"n": 5010, "win": 60.3, "ex": 3.08, "t": 16.9}},
    "相對強弱為正(強於大盤) ＋ 大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 17227, "win": 57.4, "ex": 0.33, "t": 7.44}, "10": {"n": 17227, "win": 60.2, "ex": 0.56, "t": 8.63}, "20": {"n": 17227, "win": 60.8, "ex": 1.76, "t": 18.61}},
    "量能區間高檔(≥90百分位) ＋ 大盤跌破60日均線 ＋ 近1季財報EPS優於預期": {"5": {"n": 19880, "win": 57.4, "ex": 0.23, "t": 6.32}, "10": {"n": 19880, "win": 61.1, "ex": 0.41, "t": 8.3}, "20": {"n": 19880, "win": 60.2, "ex": 0.5, "t": 7.23}},
    "大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 半年強勢(6-1月勝大盤≥10%)": {"5": {"n": 28332, "win": 58.5, "ex": 0.6, "t": 17.01}, "10": {"n": 28332, "win": 62.4, "ex": 1.09, "t": 21.83}, "20": {"n": 28332, "win": 61.0, "ex": 1.75, "t": 24.62}},
    "相對強弱為負(弱於大盤) ＋ 大盤跌破20日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": {"5": {"n": 38886, "win": 56.7, "ex": 0.27, "t": 10.1}, "10": {"n": 38886, "win": 59.3, "ex": 0.56, "t": 14.32}, "20": {"n": 38886, "win": 59.7, "ex": 0.86, "t": 15.44}},
    "大盤跌破20日均線 ＋ 大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": {"5": {"n": 48604, "win": 56.4, "ex": 0.09, "t": 3.73}, "10": {"n": 48604, "win": 59.5, "ex": 0.17, "t": 4.96}, "20": {"n": 48604, "win": 58.9, "ex": 0.44, "t": 8.89}},
    "大盤跌破60日均線 ＋ 近1季財報EPS低於預期 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 7988, "win": 56.5, "ex": 0.36, "t": 5.5}, "10": {"n": 7988, "win": 60.9, "ex": 0.87, "t": 9.27}, "20": {"n": 7988, "win": 60.6, "ex": 1.67, "t": 12.06}},
    "量能區間高檔(≥90百分位) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"5": {"n": 8517, "win": 54.1, "ex": 0.3, "t": 3.99}, "10": {"n": 8517, "win": 55.1, "ex": 0.75, "t": 7.18}, "20": {"n": 8517, "win": 55.3, "ex": 1.26, "t": 8.57}},
    "多方力道≥80 ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"5": {"n": 1778, "win": 51.4, "ex": 0.46, "t": 2.26}, "10": {"n": 1778, "win": 53.5, "ex": 1.37, "t": 4.81}, "20": {"n": 1778, "win": 56.0, "ex": 3.15, "t": 7.85}},
    "大盤跌破20日均線 ＋ 近1季財報EPS低於預期 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 10828, "win": 55.0, "ex": 0.26, "t": 4.45}, "10": {"n": 10828, "win": 57.9, "ex": 0.7, "t": 8.16}, "20": {"n": 10828, "win": 58.2, "ex": 1.17, "t": 9.39}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 5200, "win": 58.2, "ex": 0.59, "t": 7.18}, "10": {"n": 5200, "win": 64.9, "ex": 1.34, "t": 12.07}, "20": {"n": 5200, "win": 62.2, "ex": 1.38, "t": 8.8}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": {"5": {"n": 7801, "win": 60.0, "ex": 0.25, "t": 4.09}, "10": {"n": 7801, "win": 65.1, "ex": 0.6, "t": 7.29}, "20": {"n": 7801, "win": 63.9, "ex": 0.63, "t": 5.39}},
    "大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 半年強勢(6-1月勝大盤≥10%)": {"5": {"n": 21180, "win": 58.4, "ex": 0.39, "t": 9.82}, "10": {"n": 21180, "win": 62.2, "ex": 0.71, "t": 12.41}, "20": {"n": 21180, "win": 61.0, "ex": 1.23, "t": 15.21}},
    "相對強弱為負(弱於大盤) ＋ 量能區間高檔(≥90百分位) ＋ 大盤跌破60日均線": {"5": {"n": 15926, "win": 57.3, "ex": 0.32, "t": 7.62}, "10": {"n": 15926, "win": 62.8, "ex": 0.7, "t": 12.63}, "20": {"n": 15926, "win": 60.7, "ex": 0.57, "t": 7.51}},
    "大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": {"5": {"n": 6584, "win": 58.3, "ex": 0.28, "t": 4.14}, "10": {"n": 6584, "win": 63.9, "ex": 0.65, "t": 7.09}, "20": {"n": 6584, "win": 63.0, "ex": 0.83, "t": 6.35}},
    "多方力道≥80 ＋ 近20日財報跳空上漲 ＋ 短線過熱(高於月線≥20%)": {"5": {"n": 2054, "win": 54.5, "ex": 0.74, "t": 4.39}, "10": {"n": 2054, "win": 57.2, "ex": 2.14, "t": 9.28}, "20": {"n": 2054, "win": 59.0, "ex": 3.31, "t": 10.2}},
    "KDJ近3日內黃金交叉 ＋ 大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 11438, "win": 58.5, "ex": 0.54, "t": 9.9}, "10": {"n": 11438, "win": 64.7, "ex": 1.13, "t": 14.97}, "20": {"n": 11438, "win": 61.5, "ex": 1.73, "t": 15.58}},
    "大盤跌破20日均線 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 近5日跌幅≥8%(短線超跌)": {"5": {"n": 7302, "win": 57.3, "ex": 1.09, "t": 13.28}, "10": {"n": 7302, "win": 61.1, "ex": 1.91, "t": 16.28}, "20": {"n": 7302, "win": 57.9, "ex": 2.2, "t": 13.6}},
    "布林通道低檔(≤20%) ＋ 近1季財報EPS優於預期 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 25701, "win": 54.9, "ex": 0.54, "t": 15.83}, "10": {"n": 25701, "win": 56.6, "ex": 0.78, "t": 15.95}, "20": {"n": 25701, "win": 56.9, "ex": 1.24, "t": 17.56}},
    "近20日財報跳空上漲 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"5": {"n": 2311, "win": 53.8, "ex": 0.55, "t": 3.5}, "10": {"n": 2311, "win": 56.6, "ex": 1.69, "t": 7.74}, "20": {"n": 2311, "win": 57.8, "ex": 2.76, "t": 9.0}},
    "大盤站上20日均線 ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"5": {"n": 70035, "win": 53.3, "ex": 0.22, "t": 11.59}, "10": {"n": 70035, "win": 54.7, "ex": 0.47, "t": 16.99}, "20": {"n": 70035, "win": 55.1, "ex": 0.6, "t": 14.79}},
    "量能區間高檔(≥90百分位) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 近5日跌幅≥8%(短線超跌)": {"5": {"n": 5085, "win": 56.5, "ex": 0.79, "t": 8.25}, "10": {"n": 5085, "win": 58.3, "ex": 1.32, "t": 10.02}, "20": {"n": 5085, "win": 52.9, "ex": 0.98, "t": 5.47}},
    "布林通道低檔(≤20%) ＋ 相對強弱為負(弱於大盤) ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 32441, "win": 53.7, "ex": 0.45, "t": 14.44}, "10": {"n": 32441, "win": 55.5, "ex": 0.7, "t": 15.68}, "20": {"n": 32441, "win": 55.7, "ex": 1.15, "t": 17.89}},
    "多方力道≥80 ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"5": {"n": 3696, "win": 52.9, "ex": 0.63, "t": 4.63}, "10": {"n": 3696, "win": 54.7, "ex": 1.71, "t": 8.94}, "20": {"n": 3696, "win": 55.7, "ex": 2.77, "t": 10.28}},
    "布林通道低檔(≤20%) ＋ 大盤跌破20日均線 ＋ 半年強勢(6-1月勝大盤≥10%)": {"5": {"n": 22026, "win": 57.0, "ex": 0.5, "t": 13.77}, "10": {"n": 22026, "win": 61.7, "ex": 1.06, "t": 20.63}, "20": {"n": 22026, "win": 62.3, "ex": 1.29, "t": 17.73}},
    "近20日強於大盤≥10% ＋ 大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 5685, "win": 56.3, "ex": 0.4, "t": 4.45}, "10": {"n": 5685, "win": 57.3, "ex": 0.62, "t": 4.77}, "20": {"n": 5685, "win": 58.7, "ex": 2.45, "t": 13.27}},
    "相對強弱為負(弱於大盤) ＋ 大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": {"5": {"n": 27483, "win": 57.5, "ex": 0.26, "t": 8.0}, "10": {"n": 27483, "win": 62.1, "ex": 0.66, "t": 14.34}, "20": {"n": 27483, "win": 61.1, "ex": 0.88, "t": 13.37}},
    "布林通道低檔(≤20%) ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 34832, "win": 54.2, "ex": 0.46, "t": 15.29}, "10": {"n": 34832, "win": 56.0, "ex": 0.72, "t": 16.67}, "20": {"n": 34832, "win": 56.3, "ex": 1.18, "t": 18.94}},
    "近20日財報跳空上漲 ＋ 距52週高點≤5% ＋ 短線過熱(高於月線≥20%)": {"5": {"n": 1519, "win": 49.8, "ex": -0.05, "t": -0.27}, "10": {"n": 1519, "win": 53.6, "ex": 1.1, "t": 4.37}, "20": {"n": 1519, "win": 56.4, "ex": 2.34, "t": 6.62}},
    "多方力道≥65 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"5": {"n": 27110, "win": 53.7, "ex": 0.36, "t": 9.63}, "10": {"n": 27110, "win": 53.8, "ex": 0.72, "t": 13.57}, "20": {"n": 27110, "win": 55.0, "ex": 1.25, "t": 16.31}},
    "布林通道低檔(≤20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 7081, "win": 53.8, "ex": 0.35, "t": 5.08}, "10": {"n": 7081, "win": 57.2, "ex": 0.7, "t": 7.52}, "20": {"n": 7081, "win": 55.8, "ex": 0.87, "t": 6.58}},
    "大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ NR7窄幅日(近7日振幅最小)": {"5": {"n": 5565, "win": 59.7, "ex": 0.44, "t": 5.9}, "10": {"n": 5565, "win": 62.1, "ex": 0.77, "t": 7.11}, "20": {"n": 5565, "win": 60.0, "ex": 1.6, "t": 9.99}},
    "大盤跌破20日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 54495, "win": 56.2, "ex": 0.36, "t": 14.18}, "10": {"n": 54495, "win": 58.4, "ex": 0.69, "t": 18.83}, "20": {"n": 54495, "win": 58.1, "ex": 1.12, "t": 21.44}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 大盤跌破20日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": {"5": {"n": 11243, "win": 57.8, "ex": 0.09, "t": 1.69}, "10": {"n": 11243, "win": 60.3, "ex": 0.36, "t": 5.04}, "20": {"n": 11243, "win": 61.8, "ex": 0.39, "t": 3.91}},
    "布林通道低檔(≤20%) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"5": {"n": 3537, "win": 53.1, "ex": 0.5, "t": 5.69}, "10": {"n": 3537, "win": 56.0, "ex": 0.82, "t": 6.54}, "20": {"n": 3537, "win": 60.8, "ex": 1.85, "t": 10.16}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1)": {"5": {"n": 8191, "win": 53.4, "ex": 0.22, "t": 3.07}, "10": {"n": 8191, "win": 55.0, "ex": 0.69, "t": 7.03}, "20": {"n": 8191, "win": 55.7, "ex": 1.07, "t": 7.61}},
    "量能區間高檔(≥90百分位) ＋ 大盤跌破60日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 6194, "win": 56.9, "ex": 0.72, "t": 8.88}, "10": {"n": 6194, "win": 62.3, "ex": 1.38, "t": 12.81}, "20": {"n": 6194, "win": 58.8, "ex": 1.92, "t": 12.93}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 大盤跌破20日均線 ＋ 中期強勢(12-1月勝大盤≥20%)": {"5": {"n": 7434, "win": 56.5, "ex": 0.32, "t": 4.43}, "10": {"n": 7434, "win": 60.0, "ex": 0.84, "t": 8.46}, "20": {"n": 7434, "win": 59.7, "ex": 0.82, "t": 5.98}},
    "大盤跌破60日均線 ＋ 近1季財報EPS低於預期 ＋ 近5日跌幅≥8%(短線超跌)": {"5": {"n": 4049, "win": 57.2, "ex": 0.4, "t": 4.24}, "10": {"n": 4049, "win": 63.1, "ex": 1.22, "t": 9.62}, "20": {"n": 4049, "win": 60.9, "ex": 0.95, "t": 5.36}},
    "布林通道低檔(≤20%) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 半年強勢(6-1月勝大盤≥10%)": {"5": {"n": 25131, "win": 54.1, "ex": 0.51, "t": 14.11}, "10": {"n": 25131, "win": 55.7, "ex": 0.77, "t": 14.69}, "20": {"n": 25131, "win": 55.7, "ex": 1.13, "t": 15.19}},

}
# 2026-11-09 移除 F72（MACD黃金交叉＋中期強勢＋短線過熱）、F230（MACD黃金交叉＋大盤站上20日線＋短線過熱）：平均最大回撤 −17.3%／−16.6%、20日報酬 −1.0%／−0.6%
BT_HOT_COMBOS = [
    ["爆量(≥2倍均量)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "量能區間高檔(≥90百分位)", "近5日跌幅≥8%(短線超跌)"],
    ["爆量(≥1.5倍均量)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["中期強勢(12-1月勝大盤≥20%)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["KDJ近3日內死亡交叉", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"],
    ["中期強勢(12-1月勝大盤≥20%)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["中期強勢(12-1月勝大盤≥20%)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "KDJ近3日內黃金交叉", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "相對強弱為正(強於大盤)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "近20日強於大盤≥10%", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["大盤跌破60日均線", "布林通道收窄(寬度近半年最低20%)", "母子懷抱(低檔)剛形成"],
    ["KDJ近3日內黃金交叉", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS優於預期", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "KDJ近3日內黃金交叉", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["回後買上漲全通過", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["大盤站上60日均線", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "KDJ近3日內黃金交叉", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"],
    ["強勢突破盤", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["連續放量(近3日均量≥1.5倍前20日均量)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "漲時量≥跌時量1.5倍(近20日)", "近5日跌幅≥8%(短線超跌)"],
    ["KDJ近3日內死亡交叉", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"],
    ["連續放量(近3日均量≥1.5倍前20日均量)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["大盤站上60日均線", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["量能區間高檔(≥90百分位)", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "中期強勢(12-1月勝大盤≥20%)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "爆量(≥2倍均量)", "短線過熱(高於月線≥20%)"],
    ["中期強勢(12-1月勝大盤≥20%)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["中期強勢(12-1月勝大盤≥20%)", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "中期強勢(12-1月勝大盤≥20%)", "夜星剛形成"],
    ["布林通道高檔(≥80%)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["強勢突破盤", "KDJ近3日內黃金交叉", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["回後買上漲全通過", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS優於預期", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["半年強勢(6-1月勝大盤≥10%)", "漲時量≥跌時量1.5倍(近20日)", "母子懷抱(高檔)剛形成"],
    ["近20日強於大盤≥10%", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS低於預期", "均線多頭排列(5>20>60且站上月線)", "近5日跌幅≥8%(短線超跌)"],
    ["量能區間高檔(≥90百分位)", "均線多頭排列(5>20>60且站上月線)", "近5日跌幅≥8%(短線超跌)"],
    ["KDJ近3日內死亡交叉", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["連續放量(近3日均量≥1.5倍前20日均量)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["回後買上漲全通過", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "相對強弱為正(強於大盤)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "近20日強於大盤≥10%", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "KDJ近3日內死亡交叉", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["半年強勢(6-1月勝大盤≥10%)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["回後買上漲全通過", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["多方力道≥65", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["大盤站上20日均線", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["中期強勢(12-1月勝大盤≥20%)", "CMF資金流買方佔優(近20日≥0.1)", "夜星剛形成"],
    ["多方力道≥65", "KDJ近3日內死亡交叉", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "KDJ近3日內死亡交叉", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "均線多頭排列(5>20>60且站上月線)", "近5日跌幅≥8%(短線超跌)"],
    ["量能區間高檔(≥90百分位)", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "量能區間高檔(≥90百分位)", "短線過熱(高於月線≥20%)"],
    ["回後買上漲全通過", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["半年強勢(6-1月勝大盤≥10%)", "均線多頭排列(5>20>60且站上月線)", "近5日跌幅≥8%(短線超跌)"],
    ["KDJ近3日內黃金交叉", "KDJ近3日內死亡交叉", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["半年強勢(6-1月勝大盤≥10%)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["均線多頭排列(5>20>60且站上月線)", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["爆量(≥2倍均量)", "創52週新高", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS低於預期", "布林通道收窄(寬度近半年最低20%)", "近5日跌幅≥8%(短線超跌)"],
    ["CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["KDJ近3日內黃金交叉", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["爆量(≥1.5倍均量)", "近1季財報EPS大幅優於預期(≥10%)", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["漲時量≥跌時量1.5倍(近20日)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["均線多頭排列(5>20>60且站上月線)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["近3日向上跳空缺口", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "大盤站上20日均線", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "創52週新高", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["相對強弱為正(強於大盤)", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["近20日強於大盤≥10%", "半年強勢(6-1月勝大盤≥10%)", "近5日跌幅≥8%(短線超跌)"],
    ["近1季財報EPS低於預期", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "大盤站上60日均線", "近5日跌幅≥8%(短線超跌)"],
    ["KDJ近3日內黃金交叉", "近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["半年強勢(6-1月勝大盤≥10%)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "距52週高點≤5%", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS優於預期", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS優於預期", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["均線多頭排列(5>20>60且站上月線)", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["CMF資金流買方佔優(近20日≥0.1)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "短線過熱(高於月線≥20%)"],
    ["近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "相對強弱為正(強於大盤)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "近20日強於大盤≥10%", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["大盤站上60日均線", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS優於預期", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS大幅優於預期(≥10%)", "中期強勢(12-1月勝大盤≥20%)", "夜星剛形成"],
    ["爆量(≥2倍均量)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "創52週新高", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["大盤站上60日均線", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "近20日強於大盤≥10%", "近5日跌幅≥8%(短線超跌)"],
    ["多方力道≥80", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["量能區間高檔(≥90百分位)", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["大盤站上60日均線", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "短線過熱(高於月線≥20%)"],
    ["漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "MACD近3日內黃金交叉", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "相對強弱為正(強於大盤)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "近20日強於大盤≥10%", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "相對強弱為正(強於大盤)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "近20日強於大盤≥10%", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["均線多頭排列(5>20>60且站上月線)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS低於預期", "中期強勢(12-1月勝大盤≥20%)", "夜星剛形成"],
    ["布林通道高檔(≥80%)", "短線過熱(高於月線≥20%)", "母子懷抱(高檔)剛形成"],
    ["半年強勢(6-1月勝大盤≥10%)", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["MACD近3日內黃金交叉", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "半年強勢(6-1月勝大盤≥10%)", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內黃金交叉", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS優於預期", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["大盤站上20日均線", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["回後買上漲全通過", "近3日向上跳空缺口", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS低於預期", "CMF資金流買方佔優(近20日≥0.1)", "短線過熱(高於月線≥20%)"],
    ["大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "布林通道高檔(≥80%)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["KDJ近3日內死亡交叉", "距52週高點≤5%", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["大盤站上60日均線", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["半年強勢(6-1月勝大盤≥10%)", "漲時量≥跌時量1.5倍(近20日)", "近5日跌幅≥8%(短線超跌)"],
    ["漲時量≥跌時量1.5倍(近20日)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["多方力道≥65", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["大盤站上60日均線", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "大盤站上20日均線", "近5日跌幅≥8%(短線超跌)"],
    ["布林通道高檔(≥80%)", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["大盤跌破60日均線", "近3日向上跳空缺口", "母子懷抱(低檔)剛形成"],
    ["近20日強於大盤≥10%", "回後買上漲全通過", "短線過熱(高於月線≥20%)"],
    ["MACD近3日內黃金交叉", "爆量(≥1.5倍均量)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["相對強弱為正(強於大盤)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["近20日強於大盤≥10%", "量能斜率轉強(近5日均量>近10日均量20%以上)", "短線過熱(高於月線≥20%)"],
    ["量能斜率轉強(近5日均量>近10日均量20%以上)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["近1季財報EPS低於預期", "短線過熱(高於月線≥20%)"],
    ["OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["多方力道≥80", "近1季財報EPS優於預期", "短線過熱(高於月線≥20%)"],
    ["強勢突破盤", "連續放量(近3日均量≥1.5倍前20日均量)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "漲時量≥跌時量1.5倍(近20日)", "短線過熱(高於月線≥20%)"],
    ["布林通道高檔(≥80%)", "大盤站上60日均線", "短線過熱(高於月線≥20%)"],
    ["回後買上漲全通過", "均線多頭排列(5>20>60且站上月線)", "短線過熱(高於月線≥20%)"],
    ["半年強勢(6-1月勝大盤≥10%)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],
    ["均線多頭排列(5>20>60且站上月線)", "OBV能量潮創60日新高", "短線過熱(高於月線≥20%)"],

    ["目標價上檔空間≥40%", "中期強勢(12-1月勝大盤≥20%)"],   # 2026-10-20 新增（S&P500 三年六段、目標價回測）：飆股比例 5.5%（全體 5.5 倍；三年各 3.8／13.8／3.5 倍）
]
BT_HOT_STATS = {
    "爆量(≥2倍均量) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 700, "moonshotN": 57, "pct": 8.1, "avg": 57.4}, "20": {"n": 700, "moonshotN": 95, "pct": 13.6, "avg": 59.6}},
    "多方力道≥80 ＋ 量能區間高檔(≥90百分位) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 139, "moonshotN": 11, "pct": 7.9, "avg": 55.2}, "20": {"n": 139, "moonshotN": 19, "pct": 13.7, "avg": 47.8}},
    "爆量(≥1.5倍均量) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1271, "moonshotN": 96, "pct": 7.6, "avg": 52.5}, "20": {"n": 1271, "moonshotN": 181, "pct": 14.2, "avg": 57.6}},
    "KDJ近3日內死亡交叉 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 521, "moonshotN": 39, "pct": 7.5, "avg": 63.4}, "20": {"n": 521, "moonshotN": 62, "pct": 11.9, "avg": 57.9}},
    "爆量(≥1.5倍均量) ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 857, "moonshotN": 56, "pct": 6.5, "avg": 48.6}, "20": {"n": 857, "moonshotN": 95, "pct": 11.1, "avg": 57.1}},
    "KDJ近3日內死亡交叉 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1089, "moonshotN": 76, "pct": 7.0, "avg": 53.7}, "20": {"n": 1089, "moonshotN": 142, "pct": 13.0, "avg": 54.2}},
    "近1季財報EPS大幅優於預期(≥10%) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2351, "moonshotN": 155, "pct": 6.6, "avg": 45.5}, "20": {"n": 2351, "moonshotN": 325, "pct": 13.8, "avg": 52.8}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1601, "moonshotN": 109, "pct": 6.8, "avg": 50.6}, "20": {"n": 1601, "moonshotN": 192, "pct": 12.0, "avg": 56.2}},
    "中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3113, "moonshotN": 212, "pct": 6.8, "avg": 53.4}, "20": {"n": 3113, "moonshotN": 434, "pct": 13.9, "avg": 55.0}},
    "爆量(≥2倍均量) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1123, "moonshotN": 72, "pct": 6.4, "avg": 63.8}, "20": {"n": 1123, "moonshotN": 115, "pct": 10.2, "avg": 59.4}},
    "多方力道≥80 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 770, "moonshotN": 51, "pct": 6.6, "avg": 63.2}, "20": {"n": 770, "moonshotN": 79, "pct": 10.3, "avg": 64.5}},
    "KDJ近3日內死亡交叉 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 680, "moonshotN": 51, "pct": 7.5, "avg": 65.5}, "20": {"n": 680, "moonshotN": 78, "pct": 11.5, "avg": 62.0}},
    "中期強勢(12-1月勝大盤≥20%) ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1601, "moonshotN": 111, "pct": 6.9, "avg": 49.2}, "20": {"n": 1601, "moonshotN": 236, "pct": 14.7, "avg": 55.0}},
    "爆量(≥2倍均量) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1254, "moonshotN": 83, "pct": 6.6, "avg": 57.1}, "20": {"n": 1254, "moonshotN": 136, "pct": 10.8, "avg": 59.0}},
    "KDJ近3日內黃金交叉 ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1270, "moonshotN": 79, "pct": 6.2, "avg": 52.2}, "20": {"n": 1270, "moonshotN": 123, "pct": 9.7, "avg": 56.7}},
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 76, "moonshotN": 4, "pct": 5.3, "avg": 82.3}, "20": {"n": 76, "moonshotN": 15, "pct": 19.7, "avg": 58.3}},
    "KDJ近3日內死亡交叉 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 293, "moonshotN": 22, "pct": 7.5, "avg": 70.4}, "20": {"n": 293, "moonshotN": 40, "pct": 13.7, "avg": 62.2}},
    "中期強勢(12-1月勝大盤≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1655, "moonshotN": 119, "pct": 7.2, "avg": 53.2}, "20": {"n": 1655, "moonshotN": 215, "pct": 13.0, "avg": 58.6}},
    "爆量(≥1.5倍均量) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2199, "moonshotN": 140, "pct": 6.4, "avg": 52.2}, "20": {"n": 2199, "moonshotN": 251, "pct": 11.4, "avg": 56.9}},
    "爆量(≥1.5倍均量) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1990, "moonshotN": 127, "pct": 6.4, "avg": 57.5}, "20": {"n": 1990, "moonshotN": 221, "pct": 11.1, "avg": 56.8}},
    "KDJ近3日內黃金交叉 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1069, "moonshotN": 71, "pct": 6.6, "avg": 52.5}, "20": {"n": 1069, "moonshotN": 108, "pct": 10.1, "avg": 57.5}},
    "KDJ近3日內黃金交叉 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1319, "moonshotN": 84, "pct": 6.4, "avg": 51.0}, "20": {"n": 1319, "moonshotN": 152, "pct": 11.5, "avg": 54.8}},
    "KDJ近3日內黃金交叉 ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1481, "moonshotN": 91, "pct": 6.1, "avg": 51.8}, "20": {"n": 1481, "moonshotN": 147, "pct": 9.9, "avg": 55.8}},
    "大盤站上20日均線 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3522, "moonshotN": 228, "pct": 6.5, "avg": 51.3}, "20": {"n": 3522, "moonshotN": 485, "pct": 13.8, "avg": 54.4}},
    "中期強勢(12-1月勝大盤≥20%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3449, "moonshotN": 217, "pct": 6.3, "avg": 51.6}, "20": {"n": 3449, "moonshotN": 452, "pct": 13.1, "avg": 54.4}},
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4134, "moonshotN": 254, "pct": 6.1, "avg": 51.3}, "20": {"n": 4134, "moonshotN": 530, "pct": 12.8, "avg": 54.0}},
    "相對強弱為正(強於大盤) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4119, "moonshotN": 253, "pct": 6.1, "avg": 51.3}, "20": {"n": 4119, "moonshotN": 529, "pct": 12.8, "avg": 54.0}},
    "多方力道≥80 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1444, "moonshotN": 87, "pct": 6.0, "avg": 59.4}, "20": {"n": 1444, "moonshotN": 158, "pct": 10.9, "avg": 59.2}},
    "爆量(≥1.5倍均量) ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1832, "moonshotN": 109, "pct": 5.9, "avg": 49.0}, "20": {"n": 1832, "moonshotN": 197, "pct": 10.8, "avg": 55.2}},
    "多方力道≥80 ＋ KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1533, "moonshotN": 93, "pct": 6.1, "avg": 55.1}, "20": {"n": 1533, "moonshotN": 155, "pct": 10.1, "avg": 53.2}},
    "近20日強於大盤≥10% ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4061, "moonshotN": 247, "pct": 6.1, "avg": 51.6}, "20": {"n": 4061, "moonshotN": 525, "pct": 12.9, "avg": 54.1}},
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2494, "moonshotN": 147, "pct": 5.9, "avg": 53.8}, "20": {"n": 2494, "moonshotN": 236, "pct": 9.5, "avg": 56.0}},
    "爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2666, "moonshotN": 156, "pct": 5.9, "avg": 54.6}, "20": {"n": 2666, "moonshotN": 272, "pct": 10.2, "avg": 55.6}},
    "KDJ近3日內黃金交叉 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2488, "moonshotN": 147, "pct": 5.9, "avg": 53.8}, "20": {"n": 2488, "moonshotN": 236, "pct": 9.5, "avg": 56.0}},
    "KDJ近3日內黃金交叉 ＋ 近20日強於大盤≥10% ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2470, "moonshotN": 146, "pct": 5.9, "avg": 53.9}, "20": {"n": 2470, "moonshotN": 234, "pct": 9.5, "avg": 56.2}},
    "相對強弱為正(強於大盤) ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2660, "moonshotN": 156, "pct": 5.9, "avg": 54.6}, "20": {"n": 2660, "moonshotN": 272, "pct": 10.2, "avg": 55.6}},
    "爆量(≥1.5倍均量) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1769, "moonshotN": 105, "pct": 5.9, "avg": 56.2}, "20": {"n": 1769, "moonshotN": 169, "pct": 9.6, "avg": 55.6}},
    "爆量(≥2倍均量) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1173, "moonshotN": 68, "pct": 5.8, "avg": 60.1}, "20": {"n": 1173, "moonshotN": 109, "pct": 9.3, "avg": 60.7}},
    "大盤跌破60日均線 ＋ 布林通道收窄(寬度近半年最低20%) ＋ 母子懷抱(低檔)剛形成": {"10": {"n": 87, "moonshotN": 6, "pct": 6.9, "avg": 45.0}, "20": {"n": 87, "moonshotN": 16, "pct": 18.4, "avg": 57.2}},
    "KDJ近3日內黃金交叉 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2074, "moonshotN": 128, "pct": 6.2, "avg": 51.1}, "20": {"n": 2074, "moonshotN": 213, "pct": 10.3, "avg": 55.8}},
    "近1季財報EPS優於預期 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2804, "moonshotN": 175, "pct": 6.2, "avg": 47.3}, "20": {"n": 2804, "moonshotN": 380, "pct": 13.6, "avg": 53.4}},
    "多方力道≥65 ＋ KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2100, "moonshotN": 125, "pct": 6.0, "avg": 55.2}, "20": {"n": 2100, "moonshotN": 203, "pct": 9.7, "avg": 54.6}},
    "多方力道≥65 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3579, "moonshotN": 214, "pct": 6.0, "avg": 50.5}, "20": {"n": 3579, "moonshotN": 443, "pct": 12.4, "avg": 53.1}},
    "近20日強於大盤≥10% ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2627, "moonshotN": 152, "pct": 5.8, "avg": 55.1}, "20": {"n": 2627, "moonshotN": 268, "pct": 10.2, "avg": 55.9}},
    "回後買上漲全通過 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 826, "moonshotN": 48, "pct": 5.8, "avg": 51.9}, "20": {"n": 826, "moonshotN": 75, "pct": 9.1, "avg": 60.6}},
    "布林通道高檔(≥80%) ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2642, "moonshotN": 151, "pct": 5.7, "avg": 55.1}, "20": {"n": 2642, "moonshotN": 268, "pct": 10.1, "avg": 55.8}},
    "爆量(≥1.5倍均量) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1254, "moonshotN": 71, "pct": 5.7, "avg": 46.9}, "20": {"n": 1254, "moonshotN": 143, "pct": 11.4, "avg": 53.3}},
    "爆量(≥2倍均量) ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1502, "moonshotN": 86, "pct": 5.7, "avg": 58.7}, "20": {"n": 1502, "moonshotN": 140, "pct": 9.3, "avg": 57.8}},
    "KDJ近3日內黃金交叉 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1929, "moonshotN": 117, "pct": 6.1, "avg": 56.3}, "20": {"n": 1929, "moonshotN": 194, "pct": 10.1, "avg": 54.9}},
    "KDJ近3日內死亡交叉 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1701, "moonshotN": 104, "pct": 6.1, "avg": 52.5}, "20": {"n": 1701, "moonshotN": 189, "pct": 11.1, "avg": 53.8}},
    "大盤站上20日均線 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2881, "moonshotN": 175, "pct": 6.1, "avg": 53.4}, "20": {"n": 2881, "moonshotN": 300, "pct": 10.4, "avg": 57.4}},
    "布林通道高檔(≥80%) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3904, "moonshotN": 235, "pct": 6.0, "avg": 51.8}, "20": {"n": 3904, "moonshotN": 501, "pct": 12.8, "avg": 54.2}},
    "爆量(≥1.5倍均量) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2277, "moonshotN": 136, "pct": 6.0, "avg": 55.3}, "20": {"n": 2277, "moonshotN": 243, "pct": 10.7, "avg": 56.4}},
    "KDJ近3日內黃金交叉 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2103, "moonshotN": 125, "pct": 5.9, "avg": 53.7}, "20": {"n": 2103, "moonshotN": 209, "pct": 9.9, "avg": 55.8}},
    "大盤站上60日均線 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3824, "moonshotN": 224, "pct": 5.9, "avg": 49.4}, "20": {"n": 3824, "moonshotN": 487, "pct": 12.7, "avg": 53.1}},
    "爆量(≥1.5倍均量) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2208, "moonshotN": 127, "pct": 5.8, "avg": 56.5}, "20": {"n": 2208, "moonshotN": 209, "pct": 9.5, "avg": 57.5}},
    "爆量(≥2倍均量) ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1066, "moonshotN": 62, "pct": 5.8, "avg": 52.1}, "20": {"n": 1066, "moonshotN": 107, "pct": 10.0, "avg": 58.3}},
    "爆量(≥2倍均量) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1296, "moonshotN": 75, "pct": 5.8, "avg": 61.4}, "20": {"n": 1296, "moonshotN": 126, "pct": 9.7, "avg": 59.5}},
    "量能區間高檔(≥90百分位) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3307, "moonshotN": 192, "pct": 5.8, "avg": 53.0}, "20": {"n": 3307, "moonshotN": 362, "pct": 10.9, "avg": 54.6}},
    "多方力道≥65 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1204, "moonshotN": 68, "pct": 5.6, "avg": 59.2}, "20": {"n": 1204, "moonshotN": 108, "pct": 9.0, "avg": 61.0}},
    "KDJ近3日內黃金交叉 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1198, "moonshotN": 73, "pct": 6.1, "avg": 57.8}, "20": {"n": 1198, "moonshotN": 112, "pct": 9.3, "avg": 59.2}},
    "KDJ近3日內死亡交叉 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1534, "moonshotN": 93, "pct": 6.1, "avg": 58.4}, "20": {"n": 1534, "moonshotN": 174, "pct": 11.3, "avg": 53.6}},
    "布林通道高檔(≥80%) ＋ KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2391, "moonshotN": 141, "pct": 5.9, "avg": 53.6}, "20": {"n": 2391, "moonshotN": 224, "pct": 9.4, "avg": 56.8}},
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1535, "moonshotN": 89, "pct": 5.8, "avg": 59.6}, "20": {"n": 1535, "moonshotN": 143, "pct": 9.3, "avg": 58.3}},
    "相對強弱為正(強於大盤) ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1531, "moonshotN": 89, "pct": 5.8, "avg": 59.6}, "20": {"n": 1531, "moonshotN": 143, "pct": 9.3, "avg": 58.3}},
    "近20日強於大盤≥10% ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1511, "moonshotN": 88, "pct": 5.8, "avg": 59.9}, "20": {"n": 1511, "moonshotN": 141, "pct": 9.3, "avg": 58.6}},
    "強勢突破盤 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2206, "moonshotN": 126, "pct": 5.7, "avg": 51.9}, "20": {"n": 2206, "moonshotN": 275, "pct": 12.5, "avg": 53.9}},
    "KDJ近3日內死亡交叉 ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 560, "moonshotN": 34, "pct": 6.1, "avg": 53.1}, "20": {"n": 560, "moonshotN": 62, "pct": 11.1, "avg": 55.3}},
    "連續放量(近3日均量≥1.5倍前20日均量) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2594, "moonshotN": 152, "pct": 5.9, "avg": 58.2}, "20": {"n": 2594, "moonshotN": 261, "pct": 10.1, "avg": 58.0}},
    "爆量(≥2倍均量) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1425, "moonshotN": 83, "pct": 5.8, "avg": 61.3}, "20": {"n": 1425, "moonshotN": 128, "pct": 9.0, "avg": 59.6}},
    "多方力道≥65 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2175, "moonshotN": 125, "pct": 5.7, "avg": 54.9}, "20": {"n": 2175, "moonshotN": 218, "pct": 10.0, "avg": 56.9}},
    "MACD近3日內黃金交叉 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 467, "moonshotN": 26, "pct": 5.6, "avg": 43.7}, "20": {"n": 467, "moonshotN": 53, "pct": 11.3, "avg": 47.9}},
    "KDJ近3日內死亡交叉 ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1078, "moonshotN": 60, "pct": 5.6, "avg": 53.6}, "20": {"n": 1078, "moonshotN": 115, "pct": 10.7, "avg": 50.2}},
    "爆量(≥1.5倍均量) ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2419, "moonshotN": 133, "pct": 5.5, "avg": 53.9}, "20": {"n": 2419, "moonshotN": 242, "pct": 10.0, "avg": 55.8}},
    "多方力道≥80 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 348, "moonshotN": 18, "pct": 5.2, "avg": 45.8}, "20": {"n": 348, "moonshotN": 35, "pct": 10.1, "avg": 45.0}},
    "KDJ近3日內死亡交叉 ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 904, "moonshotN": 56, "pct": 6.2, "avg": 58.0}, "20": {"n": 904, "moonshotN": 104, "pct": 11.5, "avg": 56.0}},
    "爆量(≥2倍均量) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1103, "moonshotN": 64, "pct": 5.8, "avg": 61.1}, "20": {"n": 1103, "moonshotN": 98, "pct": 8.9, "avg": 60.8}},
    "KDJ近3日內黃金交叉 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 670, "moonshotN": 38, "pct": 5.7, "avg": 50.8}, "20": {"n": 670, "moonshotN": 64, "pct": 9.6, "avg": 58.1}},
    "連續放量(近3日均量≥1.5倍前20日均量) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1960, "moonshotN": 112, "pct": 5.7, "avg": 57.0}, "20": {"n": 1960, "moonshotN": 180, "pct": 9.2, "avg": 56.6}},
    "量能區間高檔(≥90百分位) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2978, "moonshotN": 167, "pct": 5.6, "avg": 55.0}, "20": {"n": 2978, "moonshotN": 336, "pct": 11.3, "avg": 54.1}},
    "爆量(≥2倍均量) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 692, "moonshotN": 36, "pct": 5.2, "avg": 48.1}, "20": {"n": 692, "moonshotN": 70, "pct": 10.1, "avg": 52.2}},
    "漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 85, "moonshotN": 5, "pct": 5.9, "avg": 74.9}, "20": {"n": 85, "moonshotN": 15, "pct": 17.6, "avg": 61.0}},
    "大盤站上60日均線 ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 93, "moonshotN": 5, "pct": 5.4, "avg": 77.6}, "20": {"n": 93, "moonshotN": 16, "pct": 17.2, "avg": 58.4}},
    "量能區間高檔(≥90百分位) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1980, "moonshotN": 125, "pct": 6.3, "avg": 50.5}, "20": {"n": 1980, "moonshotN": 259, "pct": 13.1, "avg": 54.7}},
    "多方力道≥80 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2576, "moonshotN": 156, "pct": 6.1, "avg": 52.6}, "20": {"n": 2576, "moonshotN": 327, "pct": 12.7, "avg": 53.7}},
    "布林通道高檔(≥80%) ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1527, "moonshotN": 88, "pct": 5.8, "avg": 59.9}, "20": {"n": 1527, "moonshotN": 143, "pct": 9.4, "avg": 58.3}},
    "中期強勢(12-1月勝大盤≥20%) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2071, "moonshotN": 120, "pct": 5.8, "avg": 52.3}, "20": {"n": 2071, "moonshotN": 261, "pct": 12.6, "avg": 53.6}},
    "爆量(≥2倍均量) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1235, "moonshotN": 70, "pct": 5.7, "avg": 59.8}, "20": {"n": 1235, "moonshotN": 106, "pct": 8.6, "avg": 59.3}},
    "中期強勢(12-1月勝大盤≥20%) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3605, "moonshotN": 204, "pct": 5.7, "avg": 50.4}, "20": {"n": 3605, "moonshotN": 433, "pct": 12.0, "avg": 52.6}},
    "KDJ近3日內黃金交叉 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2285, "moonshotN": 127, "pct": 5.6, "avg": 50.2}, "20": {"n": 2285, "moonshotN": 216, "pct": 9.5, "avg": 55.0}},
    "KDJ近3日內黃金交叉 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2117, "moonshotN": 119, "pct": 5.6, "avg": 53.1}, "20": {"n": 2117, "moonshotN": 198, "pct": 9.4, "avg": 54.8}},
    "連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3496, "moonshotN": 193, "pct": 5.5, "avg": 55.6}, "20": {"n": 3496, "moonshotN": 321, "pct": 9.2, "avg": 56.7}},
    "相對強弱為正(強於大盤) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3489, "moonshotN": 193, "pct": 5.5, "avg": 55.6}, "20": {"n": 3489, "moonshotN": 321, "pct": 9.2, "avg": 56.7}},
    "近20日強於大盤≥10% ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 夜星剛形成": {"10": {"n": 217, "moonshotN": 12, "pct": 5.5, "avg": 45.2}, "20": {"n": 217, "moonshotN": 19, "pct": 8.8, "avg": 52.6}},
    "布林通道高檔(≥80%) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3463, "moonshotN": 188, "pct": 5.4, "avg": 56.0}, "20": {"n": 3463, "moonshotN": 320, "pct": 9.2, "avg": 56.8}},
    "爆量(≥1.5倍均量) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1887, "moonshotN": 101, "pct": 5.4, "avg": 54.8}, "20": {"n": 1887, "moonshotN": 168, "pct": 8.9, "avg": 56.7}},
    "爆量(≥1.5倍均量) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2083, "moonshotN": 113, "pct": 5.4, "avg": 55.5}, "20": {"n": 2083, "moonshotN": 206, "pct": 9.9, "avg": 56.1}},
    "爆量(≥2倍均量) ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1387, "moonshotN": 75, "pct": 5.4, "avg": 51.4}, "20": {"n": 1387, "moonshotN": 129, "pct": 9.3, "avg": 58.7}},
    "強勢突破盤 ＋ KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1477, "moonshotN": 79, "pct": 5.3, "avg": 57.1}, "20": {"n": 1477, "moonshotN": 122, "pct": 8.3, "avg": 56.6}},
    "相對強弱為正(強於大盤) ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4026, "moonshotN": 212, "pct": 5.3, "avg": 52.8}, "20": {"n": 4026, "moonshotN": 411, "pct": 10.2, "avg": 53.4}},
    "量能區間高檔(≥90百分位) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2338, "moonshotN": 120, "pct": 5.1, "avg": 52.6}, "20": {"n": 2338, "moonshotN": 221, "pct": 9.5, "avg": 53.0}},
    "回後買上漲全通過 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1582, "moonshotN": 79, "pct": 5.0, "avg": 51.8}, "20": {"n": 1582, "moonshotN": 160, "pct": 10.1, "avg": 54.3}},
    "爆量(≥2倍均量) ＋ 近1季財報EPS低於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 382, "moonshotN": 24, "pct": 6.3, "avg": 71.5}, "20": {"n": 382, "moonshotN": 28, "pct": 7.3, "avg": 56.1}},
    "多方力道≥80 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2038, "moonshotN": 116, "pct": 5.7, "avg": 59.2}, "20": {"n": 2038, "moonshotN": 209, "pct": 10.3, "avg": 58.9}},
    "爆量(≥2倍均量) ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 524, "moonshotN": 30, "pct": 5.7, "avg": 52.6}, "20": {"n": 524, "moonshotN": 48, "pct": 9.2, "avg": 60.4}},
    "多方力道≥65 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2961, "moonshotN": 166, "pct": 5.6, "avg": 55.5}, "20": {"n": 2961, "moonshotN": 279, "pct": 9.4, "avg": 57.0}},
    "近20日強於大盤≥10% ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3441, "moonshotN": 188, "pct": 5.5, "avg": 56.0}, "20": {"n": 3441, "moonshotN": 318, "pct": 9.2, "avg": 56.9}},
    "近1季財報EPS優於預期 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2462, "moonshotN": 133, "pct": 5.4, "avg": 47.8}, "20": {"n": 2462, "moonshotN": 232, "pct": 9.4, "avg": 55.1}},
    "量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4044, "moonshotN": 213, "pct": 5.3, "avg": 52.7}, "20": {"n": 4044, "moonshotN": 412, "pct": 10.2, "avg": 53.4}},
    "半年強勢(6-1月勝大盤≥10%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 207, "moonshotN": 11, "pct": 5.3, "avg": 58.3}, "20": {"n": 207, "moonshotN": 29, "pct": 14.0, "avg": 54.3}},
    "近20日強於大盤≥10% ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3984, "moonshotN": 208, "pct": 5.2, "avg": 53.1}, "20": {"n": 3984, "moonshotN": 408, "pct": 10.2, "avg": 53.5}},
    "量能區間高檔(≥90百分位) ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2160, "moonshotN": 111, "pct": 5.1, "avg": 47.9}, "20": {"n": 2160, "moonshotN": 220, "pct": 10.2, "avg": 55.3}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1559, "moonshotN": 78, "pct": 5.0, "avg": 46.2}, "20": {"n": 1559, "moonshotN": 149, "pct": 9.6, "avg": 52.4}},
    "大盤站上20日均線 ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1566, "moonshotN": 78, "pct": 5.0, "avg": 49.7}, "20": {"n": 1566, "moonshotN": 167, "pct": 10.7, "avg": 54.2}},
    "近1季財報EPS低於預期 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 333, "moonshotN": 29, "pct": 8.7, "avg": 58.9}, "20": {"n": 333, "moonshotN": 32, "pct": 9.6, "avg": 61.0}},
    "量能區間高檔(≥90百分位) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 299, "moonshotN": 22, "pct": 7.4, "avg": 51.3}, "20": {"n": 299, "moonshotN": 29, "pct": 9.7, "avg": 54.8}},
    "KDJ近3日內死亡交叉 ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1373, "moonshotN": 81, "pct": 5.9, "avg": 46.4}, "20": {"n": 1373, "moonshotN": 147, "pct": 10.7, "avg": 50.3}},
    "連續放量(近3日均量≥1.5倍前20日均量) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2974, "moonshotN": 169, "pct": 5.7, "avg": 56.1}, "20": {"n": 2974, "moonshotN": 289, "pct": 9.7, "avg": 57.5}},
    "回後買上漲全通過 ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 949, "moonshotN": 53, "pct": 5.6, "avg": 48.8}, "20": {"n": 949, "moonshotN": 105, "pct": 11.1, "avg": 53.3}},
    "KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2033, "moonshotN": 112, "pct": 5.5, "avg": 55.4}, "20": {"n": 2033, "moonshotN": 207, "pct": 10.2, "avg": 52.7}},
    "KDJ近3日內死亡交叉 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2031, "moonshotN": 112, "pct": 5.5, "avg": 55.4}, "20": {"n": 2031, "moonshotN": 207, "pct": 10.2, "avg": 52.7}},
    "KDJ近3日內死亡交叉 ＋ 近20日強於大盤≥10% ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2025, "moonshotN": 111, "pct": 5.5, "avg": 55.5}, "20": {"n": 2025, "moonshotN": 205, "pct": 10.1, "avg": 52.8}},
    "布林通道高檔(≥80%) ＋ KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1800, "moonshotN": 98, "pct": 5.4, "avg": 56.4}, "20": {"n": 1800, "moonshotN": 174, "pct": 9.7, "avg": 53.5}},
    "量能區間高檔(≥90百分位) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3465, "moonshotN": 187, "pct": 5.4, "avg": 53.6}, "20": {"n": 3465, "moonshotN": 366, "pct": 10.6, "avg": 54.1}},
    "半年強勢(6-1月勝大盤≥10%) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1614, "moonshotN": 84, "pct": 5.2, "avg": 50.2}, "20": {"n": 1614, "moonshotN": 159, "pct": 9.9, "avg": 55.3}},
    "量能區間高檔(≥90百分位) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3359, "moonshotN": 170, "pct": 5.1, "avg": 54.4}, "20": {"n": 3359, "moonshotN": 356, "pct": 10.6, "avg": 53.4}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2899, "moonshotN": 149, "pct": 5.1, "avg": 50.3}, "20": {"n": 2899, "moonshotN": 261, "pct": 9.0, "avg": 56.4}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 804, "moonshotN": 39, "pct": 4.9, "avg": 49.8}, "20": {"n": 804, "moonshotN": 68, "pct": 8.5, "avg": 58.3}},
    "回後買上漲全通過 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1524, "moonshotN": 73, "pct": 4.8, "avg": 53.2}, "20": {"n": 1524, "moonshotN": 156, "pct": 10.2, "avg": 54.6}},
    "均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 99, "moonshotN": 4, "pct": 4.0, "avg": 82.3}, "20": {"n": 99, "moonshotN": 17, "pct": 17.2, "avg": 58.6}},
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 100, "moonshotN": 6, "pct": 6.0, "avg": 70.4}, "20": {"n": 100, "moonshotN": 17, "pct": 17.0, "avg": 58.6}},
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 91, "moonshotN": 5, "pct": 5.5, "avg": 77.6}, "20": {"n": 91, "moonshotN": 15, "pct": 16.5, "avg": 60.2}},
    "中期強勢(12-1月勝大盤≥20%) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 夜星剛形成": {"10": {"n": 188, "moonshotN": 11, "pct": 5.9, "avg": 43.4}, "20": {"n": 188, "moonshotN": 16, "pct": 8.5, "avg": 51.3}},
    "多方力道≥65 ＋ KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1886, "moonshotN": 105, "pct": 5.6, "avg": 55.1}, "20": {"n": 1886, "moonshotN": 193, "pct": 10.2, "avg": 53.2}},
    "爆量(≥1.5倍均量) ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2422, "moonshotN": 132, "pct": 5.5, "avg": 48.7}, "20": {"n": 2422, "moonshotN": 249, "pct": 10.3, "avg": 56.1}},
    "大盤站上20日均線 ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3382, "moonshotN": 187, "pct": 5.5, "avg": 52.2}, "20": {"n": 3382, "moonshotN": 398, "pct": 11.8, "avg": 52.4}},
    "多方力道≥80 ＋ KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1569, "moonshotN": 85, "pct": 5.4, "avg": 57.7}, "20": {"n": 1569, "moonshotN": 165, "pct": 10.5, "avg": 53.2}},
    "多方力道≥80 ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2545, "moonshotN": 138, "pct": 5.4, "avg": 55.3}, "20": {"n": 2545, "moonshotN": 293, "pct": 11.5, "avg": 55.0}},
    "量能區間高檔(≥90百分位) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2647, "moonshotN": 142, "pct": 5.4, "avg": 54.8}, "20": {"n": 2647, "moonshotN": 242, "pct": 9.1, "avg": 57.3}},
    "多方力道≥65 ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3444, "moonshotN": 181, "pct": 5.3, "avg": 53.2}, "20": {"n": 3444, "moonshotN": 357, "pct": 10.4, "avg": 53.8}},
    "大盤站上20日均線 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5294, "moonshotN": 279, "pct": 5.3, "avg": 53.3}, "20": {"n": 5294, "moonshotN": 560, "pct": 10.6, "avg": 54.0}},
    "多方力道≥80 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 411, "moonshotN": 21, "pct": 5.1, "avg": 50.1}, "20": {"n": 411, "moonshotN": 39, "pct": 9.5, "avg": 46.1}},
    "量能區間高檔(≥90百分位) ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1106, "moonshotN": 56, "pct": 5.1, "avg": 49.2}, "20": {"n": 1106, "moonshotN": 113, "pct": 10.2, "avg": 54.9}},
    "多方力道≥80 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4497, "moonshotN": 226, "pct": 5.0, "avg": 53.6}, "20": {"n": 4497, "moonshotN": 469, "pct": 10.4, "avg": 53.1}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2530, "moonshotN": 127, "pct": 5.0, "avg": 56.2}, "20": {"n": 2530, "moonshotN": 221, "pct": 8.7, "avg": 57.7}},
    "量能區間高檔(≥90百分位) ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2752, "moonshotN": 135, "pct": 4.9, "avg": 48.0}, "20": {"n": 2752, "moonshotN": 283, "pct": 10.3, "avg": 52.5}},
    "布林通道高檔(≥80%) ＋ 量能區間高檔(≥90百分位) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3852, "moonshotN": 185, "pct": 4.8, "avg": 52.5}, "20": {"n": 3852, "moonshotN": 374, "pct": 9.7, "avg": 54.3}},
    "回後買上漲全通過 ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1237, "moonshotN": 59, "pct": 4.8, "avg": 50.7}, "20": {"n": 1237, "moonshotN": 116, "pct": 9.4, "avg": 51.9}},
    "半年強勢(6-1月勝大盤≥10%) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 812, "moonshotN": 62, "pct": 7.6, "avg": 51.1}, "20": {"n": 812, "moonshotN": 85, "pct": 10.5, "avg": 53.0}},
    "KDJ近3日內黃金交叉 ＋ KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 833, "moonshotN": 52, "pct": 6.2, "avg": 55.4}, "20": {"n": 833, "moonshotN": 75, "pct": 9.0, "avg": 51.7}},
    "KDJ近3日內死亡交叉 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1780, "moonshotN": 98, "pct": 5.5, "avg": 54.7}, "20": {"n": 1780, "moonshotN": 183, "pct": 10.3, "avg": 53.7}},
    "KDJ近3日內死亡交叉 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1883, "moonshotN": 102, "pct": 5.4, "avg": 51.4}, "20": {"n": 1883, "moonshotN": 193, "pct": 10.2, "avg": 52.7}},
    "KDJ近3日內死亡交叉 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1843, "moonshotN": 99, "pct": 5.4, "avg": 52.5}, "20": {"n": 1843, "moonshotN": 190, "pct": 10.3, "avg": 52.9}},
    "半年強勢(6-1月勝大盤≥10%) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2969, "moonshotN": 161, "pct": 5.4, "avg": 54.6}, "20": {"n": 2969, "moonshotN": 334, "pct": 11.2, "avg": 52.6}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2720, "moonshotN": 143, "pct": 5.3, "avg": 53.4}, "20": {"n": 2720, "moonshotN": 224, "pct": 8.2, "avg": 57.2}},
    "均線多頭排列(5>20>60且站上月線) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2793, "moonshotN": 144, "pct": 5.2, "avg": 55.9}, "20": {"n": 2793, "moonshotN": 254, "pct": 9.1, "avg": 57.1}},
    "爆量(≥2倍均量) ＋ 創52週新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 870, "moonshotN": 44, "pct": 5.1, "avg": 58.6}, "20": {"n": 870, "moonshotN": 78, "pct": 9.0, "avg": 56.6}},
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6937, "moonshotN": 347, "pct": 5.0, "avg": 51.5}, "20": {"n": 6937, "moonshotN": 699, "pct": 10.1, "avg": 53.3}},
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6166, "moonshotN": 310, "pct": 5.0, "avg": 54.9}, "20": {"n": 6166, "moonshotN": 614, "pct": 10.0, "avg": 53.3}},
    "多方力道≥80 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4323, "moonshotN": 217, "pct": 5.0, "avg": 55.4}, "20": {"n": 4323, "moonshotN": 445, "pct": 10.3, "avg": 53.1}},
    "相對強弱為正(強於大盤) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6916, "moonshotN": 346, "pct": 5.0, "avg": 51.5}, "20": {"n": 6916, "moonshotN": 697, "pct": 10.1, "avg": 53.4}},
    "相對強弱為正(強於大盤) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6162, "moonshotN": 310, "pct": 5.0, "avg": 54.9}, "20": {"n": 6162, "moonshotN": 613, "pct": 9.9, "avg": 53.4}},
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 8204, "moonshotN": 391, "pct": 4.8, "avg": 52.4}, "20": {"n": 8204, "moonshotN": 769, "pct": 9.4, "avg": 52.9}},
    "大盤站上20日均線 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5798, "moonshotN": 281, "pct": 4.8, "avg": 52.6}, "20": {"n": 5798, "moonshotN": 580, "pct": 10.0, "avg": 52.7}},
    "近1季財報EPS低於預期 ＋ 布林通道收窄(寬度近半年最低20%) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 585, "moonshotN": 27, "pct": 4.6, "avg": 46.4}, "20": {"n": 585, "moonshotN": 68, "pct": 11.6, "avg": 49.6}},
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 83, "moonshotN": 3, "pct": 3.6, "avg": 96.9}, "20": {"n": 83, "moonshotN": 13, "pct": 15.7, "avg": 63.7}},
    "KDJ近3日內黃金交叉 ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 919, "moonshotN": 57, "pct": 6.2, "avg": 54.9}, "20": {"n": 919, "moonshotN": 89, "pct": 9.7, "avg": 58.0}},
    "爆量(≥1.5倍均量) ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1457, "moonshotN": 84, "pct": 5.8, "avg": 46.7}, "20": {"n": 1457, "moonshotN": 161, "pct": 11.1, "avg": 53.4}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 近1季財報EPS低於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 820, "moonshotN": 46, "pct": 5.6, "avg": 64.6}, "20": {"n": 820, "moonshotN": 64, "pct": 7.8, "avg": 55.5}},
    "量能區間高檔(≥90百分位) ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3636, "moonshotN": 185, "pct": 5.1, "avg": 50.4}, "20": {"n": 3636, "moonshotN": 370, "pct": 10.2, "avg": 53.9}},
    "多方力道≥65 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6053, "moonshotN": 303, "pct": 5.0, "avg": 52.1}, "20": {"n": 6053, "moonshotN": 600, "pct": 9.9, "avg": 53.0}},
    "近20日強於大盤≥10% ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6839, "moonshotN": 339, "pct": 5.0, "avg": 51.7}, "20": {"n": 6839, "moonshotN": 692, "pct": 10.1, "avg": 53.5}},
    "近20日強於大盤≥10% ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6130, "moonshotN": 305, "pct": 5.0, "avg": 55.2}, "20": {"n": 6130, "moonshotN": 609, "pct": 9.9, "avg": 53.5}},
    "漲時量≥跌時量1.5倍(近20日) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5503, "moonshotN": 273, "pct": 5.0, "avg": 55.2}, "20": {"n": 5503, "moonshotN": 555, "pct": 10.1, "avg": 53.7}},
    "大盤站上20日均線 ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2834, "moonshotN": 140, "pct": 4.9, "avg": 48.9}, "20": {"n": 2834, "moonshotN": 301, "pct": 10.6, "avg": 54.7}},
    "均線多頭排列(5>20>60且站上月線) ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2505, "moonshotN": 123, "pct": 4.9, "avg": 49.2}, "20": {"n": 2505, "moonshotN": 256, "pct": 10.2, "avg": 54.0}},
    "近3日向上跳空缺口 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2375, "moonshotN": 117, "pct": 4.9, "avg": 50.9}, "20": {"n": 2375, "moonshotN": 252, "pct": 10.6, "avg": 55.5}},
    "短線過熱(高於月線≥20%)": {"10": {"n": 8229, "moonshotN": 392, "pct": 4.8, "avg": 52.3}, "20": {"n": 8229, "moonshotN": 771, "pct": 9.4, "avg": 52.9}},
    "布林通道高檔(≥80%) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6576, "moonshotN": 316, "pct": 4.8, "avg": 51.2}, "20": {"n": 6576, "moonshotN": 642, "pct": 9.8, "avg": 54.1}},
    "KDJ近3日內黃金交叉 ＋ 創52週新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1217, "moonshotN": 58, "pct": 4.8, "avg": 51.1}, "20": {"n": 1217, "moonshotN": 117, "pct": 9.6, "avg": 54.2}},
    "大盤站上20日均線 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6796, "moonshotN": 328, "pct": 4.8, "avg": 49.5}, "20": {"n": 6796, "moonshotN": 678, "pct": 10.0, "avg": 52.5}},
    "大盤站上20日均線 ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4850, "moonshotN": 233, "pct": 4.8, "avg": 46.9}, "20": {"n": 4850, "moonshotN": 496, "pct": 10.2, "avg": 52.6}},
    "近20日強於大盤≥10% ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 8120, "moonshotN": 384, "pct": 4.7, "avg": 52.6}, "20": {"n": 8120, "moonshotN": 764, "pct": 9.4, "avg": 53.0}},
    "近20日強於大盤≥10% ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 103, "moonshotN": 6, "pct": 5.8, "avg": 70.4}, "20": {"n": 103, "moonshotN": 17, "pct": 16.5, "avg": 58.6}},
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 104, "moonshotN": 6, "pct": 5.8, "avg": 70.4}, "20": {"n": 104, "moonshotN": 17, "pct": 16.3, "avg": 58.6}},
    "短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 105, "moonshotN": 6, "pct": 5.7, "avg": 70.4}, "20": {"n": 105, "moonshotN": 17, "pct": 16.2, "avg": 58.6}},
    "近20日強於大盤≥10% ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 1287, "moonshotN": 78, "pct": 6.1, "avg": 49.5}, "20": {"n": 1287, "moonshotN": 128, "pct": 9.9, "avg": 51.1}},
    "近1季財報EPS低於預期 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 854, "moonshotN": 50, "pct": 5.9, "avg": 67.7}, "20": {"n": 854, "moonshotN": 68, "pct": 8.0, "avg": 57.5}},
    "KDJ近3日內黃金交叉 ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1285, "moonshotN": 73, "pct": 5.7, "avg": 46.7}, "20": {"n": 1285, "moonshotN": 125, "pct": 9.7, "avg": 53.8}},
    "多方力道≥80 ＋ 大盤站上60日均線 ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 426, "moonshotN": 22, "pct": 5.2, "avg": 46.7}, "20": {"n": 426, "moonshotN": 38, "pct": 8.9, "avg": 43.8}},
    "KDJ近3日內黃金交叉 ＋ 近1季財報EPS低於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 607, "moonshotN": 31, "pct": 5.1, "avg": 70.5}, "20": {"n": 607, "moonshotN": 59, "pct": 9.7, "avg": 56.1}},
    "近20日強於大盤≥10% ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4002, "moonshotN": 205, "pct": 5.1, "avg": 51.6}, "20": {"n": 4002, "moonshotN": 442, "pct": 11.0, "avg": 52.5}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1835, "moonshotN": 93, "pct": 5.1, "avg": 55.8}, "20": {"n": 1835, "moonshotN": 149, "pct": 8.1, "avg": 56.2}},
    "半年強勢(6-1月勝大盤≥10%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3382, "moonshotN": 171, "pct": 5.1, "avg": 52.5}, "20": {"n": 3382, "moonshotN": 375, "pct": 11.1, "avg": 52.4}},
    "回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1874, "moonshotN": 94, "pct": 5.0, "avg": 50.3}, "20": {"n": 1874, "moonshotN": 182, "pct": 9.7, "avg": 53.8}},
    "多方力道≥65 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5586, "moonshotN": 278, "pct": 5.0, "avg": 54.2}, "20": {"n": 5586, "moonshotN": 551, "pct": 9.9, "avg": 52.8}},
    "布林通道高檔(≥80%) ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1869, "moonshotN": 93, "pct": 5.0, "avg": 50.5}, "20": {"n": 1869, "moonshotN": 181, "pct": 9.7, "avg": 53.9}},
    "相對強弱為正(強於大盤) ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1871, "moonshotN": 94, "pct": 5.0, "avg": 50.3}, "20": {"n": 1871, "moonshotN": 181, "pct": 9.7, "avg": 54.0}},
    "大盤站上20日均線 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5899, "moonshotN": 294, "pct": 5.0, "avg": 52.7}, "20": {"n": 5899, "moonshotN": 615, "pct": 10.4, "avg": 53.7}},
    "多方力道≥65 ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2615, "moonshotN": 128, "pct": 4.9, "avg": 48.9}, "20": {"n": 2615, "moonshotN": 262, "pct": 10.0, "avg": 54.1}},
    "KDJ近3日內黃金交叉 ＋ 距52週高點≤5% ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1352, "moonshotN": 65, "pct": 4.8, "avg": 53.2}, "20": {"n": 1352, "moonshotN": 120, "pct": 8.9, "avg": 55.7}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3466, "moonshotN": 164, "pct": 4.7, "avg": 53.4}, "20": {"n": 3466, "moonshotN": 278, "pct": 8.0, "avg": 55.9}},
    "多方力道≥80 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5072, "moonshotN": 237, "pct": 4.7, "avg": 53.2}, "20": {"n": 5072, "moonshotN": 499, "pct": 9.8, "avg": 52.1}},
    "布林通道高檔(≥80%) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5840, "moonshotN": 275, "pct": 4.7, "avg": 55.3}, "20": {"n": 5840, "moonshotN": 555, "pct": 9.5, "avg": 54.1}},
    "相對強弱為正(強於大盤) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3453, "moonshotN": 163, "pct": 4.7, "avg": 53.5}, "20": {"n": 3453, "moonshotN": 277, "pct": 8.0, "avg": 56.0}},
    "相對強弱為正(強於大盤) ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3275, "moonshotN": 153, "pct": 4.7, "avg": 48.6}, "20": {"n": 3275, "moonshotN": 324, "pct": 9.9, "avg": 54.2}},
    "近20日強於大盤≥10% ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3229, "moonshotN": 152, "pct": 4.7, "avg": 48.7}, "20": {"n": 3229, "moonshotN": 322, "pct": 10.0, "avg": 54.3}},
    "近1季財報EPS優於預期 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4834, "moonshotN": 228, "pct": 4.7, "avg": 46.3}, "20": {"n": 4834, "moonshotN": 481, "pct": 10.0, "avg": 52.0}},
    "近1季財報EPS優於預期 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4360, "moonshotN": 207, "pct": 4.7, "avg": 46.7}, "20": {"n": 4360, "moonshotN": 440, "pct": 10.1, "avg": 52.5}},
    "均線多頭排列(5>20>60且站上月線) ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5378, "moonshotN": 255, "pct": 4.7, "avg": 54.1}, "20": {"n": 5378, "moonshotN": 532, "pct": 9.9, "avg": 52.3}},
    "CMF資金流買方佔優(近20日≥0.1) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3179, "moonshotN": 150, "pct": 4.7, "avg": 56.2}, "20": {"n": 3179, "moonshotN": 304, "pct": 9.6, "avg": 53.7}},
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7769, "moonshotN": 354, "pct": 4.6, "avg": 52.5}, "20": {"n": 7769, "moonshotN": 701, "pct": 9.0, "avg": 53.6}},
    "近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3291, "moonshotN": 153, "pct": 4.6, "avg": 48.6}, "20": {"n": 3291, "moonshotN": 324, "pct": 9.8, "avg": 54.2}},
    "多方力道≥65 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6419, "moonshotN": 293, "pct": 4.6, "avg": 52.5}, "20": {"n": 6419, "moonshotN": 601, "pct": 9.4, "avg": 52.1}},
    "多方力道≥80 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4889, "moonshotN": 225, "pct": 4.6, "avg": 54.7}, "20": {"n": 4889, "moonshotN": 480, "pct": 9.8, "avg": 52.6}},
    "布林通道高檔(≥80%) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7747, "moonshotN": 354, "pct": 4.6, "avg": 52.5}, "20": {"n": 7747, "moonshotN": 699, "pct": 9.0, "avg": 53.7}},
    "布林通道高檔(≥80%) ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3271, "moonshotN": 150, "pct": 4.6, "avg": 48.9}, "20": {"n": 3271, "moonshotN": 321, "pct": 9.8, "avg": 54.3}},
    "近20日強於大盤≥10% ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5636, "moonshotN": 258, "pct": 4.6, "avg": 45.7}, "20": {"n": 5636, "moonshotN": 532, "pct": 9.4, "avg": 52.2}},
    "均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6873, "moonshotN": 312, "pct": 4.5, "avg": 51.9}, "20": {"n": 6873, "moonshotN": 643, "pct": 9.4, "avg": 52.3}},
    "布林通道高檔(≥80%) ＋ 近20日強於大盤≥10% ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7665, "moonshotN": 348, "pct": 4.5, "avg": 52.7}, "20": {"n": 7665, "moonshotN": 695, "pct": 9.1, "avg": 53.8}},
    "相對強弱為正(強於大盤) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6868, "moonshotN": 312, "pct": 4.5, "avg": 51.9}, "20": {"n": 6868, "moonshotN": 643, "pct": 9.4, "avg": 52.3}},
    "大盤站上60日均線 ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1708, "moonshotN": 76, "pct": 4.4, "avg": 48.7}, "20": {"n": 1708, "moonshotN": 167, "pct": 9.8, "avg": 53.6}},
    "近1季財報EPS優於預期 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4808, "moonshotN": 208, "pct": 4.3, "avg": 45.4}, "20": {"n": 4808, "moonshotN": 449, "pct": 9.3, "avg": 50.6}},
    "近1季財報EPS大幅優於預期(≥10%) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 夜星剛形成": {"10": {"n": 270, "moonshotN": 15, "pct": 5.6, "avg": 42.4}, "20": {"n": 270, "moonshotN": 29, "pct": 10.7, "avg": 53.6}},
    "爆量(≥2倍均量) ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1155, "moonshotN": 61, "pct": 5.3, "avg": 49.9}, "20": {"n": 1155, "moonshotN": 107, "pct": 9.3, "avg": 56.6}},
    "半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4061, "moonshotN": 210, "pct": 5.2, "avg": 51.3}, "20": {"n": 4061, "moonshotN": 447, "pct": 11.0, "avg": 52.3}},
    "KDJ近3日內死亡交叉 ＋ 創52週新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 633, "moonshotN": 33, "pct": 5.2, "avg": 56.0}, "20": {"n": 633, "moonshotN": 61, "pct": 9.6, "avg": 52.7}},
    "相對強弱為正(強於大盤) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4052, "moonshotN": 210, "pct": 5.2, "avg": 51.3}, "20": {"n": 4052, "moonshotN": 446, "pct": 11.0, "avg": 52.3}},
    "大盤站上60日均線 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3187, "moonshotN": 167, "pct": 5.2, "avg": 50.5}, "20": {"n": 3187, "moonshotN": 302, "pct": 9.5, "avg": 57.2}},
    "MACD近3日內黃金交叉 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 626, "moonshotN": 32, "pct": 5.1, "avg": 41.9}, "20": {"n": 626, "moonshotN": 61, "pct": 9.7, "avg": 52.3}},
    "多方力道≥65 ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1576, "moonshotN": 78, "pct": 4.9, "avg": 52.2}, "20": {"n": 1576, "moonshotN": 147, "pct": 9.3, "avg": 53.7}},
    "多方力道≥80 ＋ 近20日強於大盤≥10% ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 460, "moonshotN": 22, "pct": 4.8, "avg": 49.9}, "20": {"n": 460, "moonshotN": 43, "pct": 9.3, "avg": 45.1}},
    "多方力道≥80 ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1124, "moonshotN": 54, "pct": 4.8, "avg": 51.3}, "20": {"n": 1124, "moonshotN": 117, "pct": 10.4, "avg": 52.1}},
    "量能區間高檔(≥90百分位) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2355, "moonshotN": 113, "pct": 4.8, "avg": 53.2}, "20": {"n": 2355, "moonshotN": 200, "pct": 8.5, "avg": 57.2}},
    "大盤站上60日均線 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5668, "moonshotN": 273, "pct": 4.8, "avg": 50.8}, "20": {"n": 5668, "moonshotN": 565, "pct": 10.0, "avg": 52.9}},
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7173, "moonshotN": 337, "pct": 4.7, "avg": 52.2}, "20": {"n": 7173, "moonshotN": 663, "pct": 9.2, "avg": 52.4}},
    "漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6986, "moonshotN": 330, "pct": 4.7, "avg": 53.1}, "20": {"n": 6986, "moonshotN": 672, "pct": 9.6, "avg": 53.2}},
    "多方力道≥65 ＋ MACD近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 527, "moonshotN": 25, "pct": 4.7, "avg": 44.9}, "20": {"n": 527, "moonshotN": 46, "pct": 8.7, "avg": 53.4}},
    "多方力道≥65 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7168, "moonshotN": 336, "pct": 4.7, "avg": 52.3}, "20": {"n": 7168, "moonshotN": 663, "pct": 9.2, "avg": 52.4}},
    "多方力道≥65 ＋ 近20日強於大盤≥10% ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7135, "moonshotN": 334, "pct": 4.7, "avg": 52.3}, "20": {"n": 7135, "moonshotN": 660, "pct": 9.3, "avg": 52.4}},
    "相對強弱為正(強於大盤) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6983, "moonshotN": 330, "pct": 4.7, "avg": 53.1}, "20": {"n": 6983, "moonshotN": 672, "pct": 9.6, "avg": 53.2}},
    "近20日強於大盤≥10% ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6965, "moonshotN": 327, "pct": 4.7, "avg": 53.2}, "20": {"n": 6965, "moonshotN": 671, "pct": 9.6, "avg": 53.2}},
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5330, "moonshotN": 246, "pct": 4.6, "avg": 54.0}, "20": {"n": 5330, "moonshotN": 513, "pct": 9.6, "avg": 52.3}},
    "近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5700, "moonshotN": 260, "pct": 4.6, "avg": 45.7}, "20": {"n": 5700, "moonshotN": 533, "pct": 9.4, "avg": 52.2}},
    "多方力道≥65 ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4972, "moonshotN": 230, "pct": 4.6, "avg": 45.4}, "20": {"n": 4972, "moonshotN": 468, "pct": 9.4, "avg": 51.0}},
    "多方力道≥80 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5329, "moonshotN": 246, "pct": 4.6, "avg": 54.0}, "20": {"n": 5329, "moonshotN": 513, "pct": 9.6, "avg": 52.3}},
    "多方力道≥80 ＋ 近20日強於大盤≥10% ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5322, "moonshotN": 246, "pct": 4.6, "avg": 54.0}, "20": {"n": 5322, "moonshotN": 513, "pct": 9.6, "avg": 52.3}},
    "相對強弱為正(強於大盤) ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5689, "moonshotN": 259, "pct": 4.6, "avg": 45.7}, "20": {"n": 5689, "moonshotN": 532, "pct": 9.4, "avg": 52.2}},
    "近20日強於大盤≥10% ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6837, "moonshotN": 310, "pct": 4.5, "avg": 52.0}, "20": {"n": 6837, "moonshotN": 642, "pct": 9.4, "avg": 52.3}},
    "均線多頭排列(5>20>60且站上月線) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6066, "moonshotN": 275, "pct": 4.5, "avg": 53.1}, "20": {"n": 6066, "moonshotN": 577, "pct": 9.5, "avg": 52.7}},
    "多方力道≥80 ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2672, "moonshotN": 118, "pct": 4.4, "avg": 55.6}, "20": {"n": 2672, "moonshotN": 260, "pct": 9.7, "avg": 52.3}},
    "近1季財報EPS低於預期 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 夜星剛形成": {"10": {"n": 123, "moonshotN": 6, "pct": 4.9, "avg": 42.8}, "20": {"n": 123, "moonshotN": 18, "pct": 14.6, "avg": 44.0}},
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%) ＋ 母子懷抱(高檔)剛形成": {"10": {"n": 90, "moonshotN": 5, "pct": 5.6, "avg": 77.6}, "20": {"n": 90, "moonshotN": 14, "pct": 15.6, "avg": 60.3}},
    "半年強勢(6-1月勝大盤≥10%) ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1515, "moonshotN": 86, "pct": 5.7, "avg": 48.0}, "20": {"n": 1515, "moonshotN": 187, "pct": 12.3, "avg": 54.5}},
    "KDJ近3日內黃金交叉 ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1748, "moonshotN": 98, "pct": 5.6, "avg": 43.9}, "20": {"n": 1748, "moonshotN": 158, "pct": 9.0, "avg": 54.2}},
    "多方力道≥80 ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1778, "moonshotN": 97, "pct": 5.5, "avg": 51.3}, "20": {"n": 1778, "moonshotN": 199, "pct": 11.2, "avg": 55.5}},
    "MACD近3日內黃金交叉 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 468, "moonshotN": 23, "pct": 4.9, "avg": 49.9}, "20": {"n": 468, "moonshotN": 42, "pct": 9.0, "avg": 50.2}},
    "布林通道高檔(≥80%) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3805, "moonshotN": 184, "pct": 4.8, "avg": 51.0}, "20": {"n": 3805, "moonshotN": 404, "pct": 10.6, "avg": 53.0}},
    "KDJ近3日內黃金交叉 ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 983, "moonshotN": 47, "pct": 4.8, "avg": 54.7}, "20": {"n": 983, "moonshotN": 80, "pct": 8.1, "avg": 58.1}},
    "近1季財報EPS優於預期 ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2391, "moonshotN": 114, "pct": 4.8, "avg": 47.1}, "20": {"n": 2391, "moonshotN": 236, "pct": 9.9, "avg": 53.4}},
    "多方力道≥65 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6305, "moonshotN": 295, "pct": 4.7, "avg": 53.4}, "20": {"n": 6305, "moonshotN": 596, "pct": 9.5, "avg": 53.1}},
    "大盤站上20日均線 ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3388, "moonshotN": 159, "pct": 4.7, "avg": 53.1}, "20": {"n": 3388, "moonshotN": 340, "pct": 10.0, "avg": 53.7}},
    "回後買上漲全通過 ＋ 近3日向上跳空缺口 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 870, "moonshotN": 41, "pct": 4.7, "avg": 46.0}, "20": {"n": 870, "moonshotN": 94, "pct": 10.8, "avg": 53.5}},
    "近1季財報EPS低於預期 ＋ CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1464, "moonshotN": 69, "pct": 4.7, "avg": 64.5}, "20": {"n": 1464, "moonshotN": 130, "pct": 8.9, "avg": 50.8}},
    "大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7520, "moonshotN": 344, "pct": 4.6, "avg": 49.1}, "20": {"n": 7520, "moonshotN": 711, "pct": 9.5, "avg": 52.4}},
    "多方力道≥65 ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2892, "moonshotN": 133, "pct": 4.6, "avg": 52.3}, "20": {"n": 2892, "moonshotN": 228, "pct": 7.9, "avg": 56.7}},
    "多方力道≥65 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6624, "moonshotN": 307, "pct": 4.6, "avg": 50.3}, "20": {"n": 6624, "moonshotN": 621, "pct": 9.4, "avg": 52.4}},
    "多方力道≥80 ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1957, "moonshotN": 90, "pct": 4.6, "avg": 55.8}, "20": {"n": 1957, "moonshotN": 168, "pct": 8.6, "avg": 60.0}},
    "多方力道≥80 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4935, "moonshotN": 228, "pct": 4.6, "avg": 51.6}, "20": {"n": 4935, "moonshotN": 485, "pct": 9.8, "avg": 52.6}},
    "相對強弱為正(強於大盤) ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7498, "moonshotN": 343, "pct": 4.6, "avg": 49.2}, "20": {"n": 7498, "moonshotN": 709, "pct": 9.5, "avg": 52.5}},
    "多方力道≥65 ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6729, "moonshotN": 300, "pct": 4.5, "avg": 52.3}, "20": {"n": 6729, "moonshotN": 594, "pct": 8.8, "avg": 53.1}},
    "布林通道高檔(≥80%) ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5429, "moonshotN": 243, "pct": 4.5, "avg": 46.2}, "20": {"n": 5429, "moonshotN": 497, "pct": 9.2, "avg": 52.6}},
    "布林通道高檔(≥80%) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3966, "moonshotN": 180, "pct": 4.5, "avg": 53.8}, "20": {"n": 3966, "moonshotN": 365, "pct": 9.2, "avg": 53.4}},
    "KDJ近3日內死亡交叉 ＋ 距52週高點≤5% ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 756, "moonshotN": 34, "pct": 4.5, "avg": 51.1}, "20": {"n": 756, "moonshotN": 60, "pct": 7.9, "avg": 50.2}},
    "相對強弱為正(強於大盤) ＋ 近1季財報EPS低於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2080, "moonshotN": 94, "pct": 4.5, "avg": 59.5}, "20": {"n": 2080, "moonshotN": 186, "pct": 8.9, "avg": 50.3}},
    "近20日強於大盤≥10% ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7420, "moonshotN": 336, "pct": 4.5, "avg": 49.4}, "20": {"n": 7420, "moonshotN": 705, "pct": 9.5, "avg": 52.5}},
    "大盤站上60日均線 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6364, "moonshotN": 287, "pct": 4.5, "avg": 50.4}, "20": {"n": 6364, "moonshotN": 599, "pct": 9.4, "avg": 52.3}},
    "半年強勢(6-1月勝大盤≥10%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 1271, "moonshotN": 57, "pct": 4.5, "avg": 45.6}, "20": {"n": 1271, "moonshotN": 95, "pct": 7.5, "avg": 50.3}},
    "漲時量≥跌時量1.5倍(近20日) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3799, "moonshotN": 172, "pct": 4.5, "avg": 54.3}, "20": {"n": 3799, "moonshotN": 348, "pct": 9.2, "avg": 53.6}},
    "多方力道≥65 ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3557, "moonshotN": 158, "pct": 4.4, "avg": 53.8}, "20": {"n": 3557, "moonshotN": 321, "pct": 9.0, "avg": 53.1}},
    "大盤站上60日均線 ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 5237, "moonshotN": 231, "pct": 4.4, "avg": 44.7}, "20": {"n": 5237, "moonshotN": 502, "pct": 9.6, "avg": 51.2}},
    "多方力道≥80 ＋ 大盤站上20日均線 ＋ 近5日跌幅≥8%(短線超跌)": {"10": {"n": 328, "moonshotN": 14, "pct": 4.3, "avg": 47.8}, "20": {"n": 328, "moonshotN": 29, "pct": 8.8, "avg": 44.0}},
    "布林通道高檔(≥80%) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6429, "moonshotN": 275, "pct": 4.3, "avg": 52.0}, "20": {"n": 6429, "moonshotN": 574, "pct": 8.9, "avg": 53.1}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2465, "moonshotN": 107, "pct": 4.3, "avg": 47.1}, "20": {"n": 2465, "moonshotN": 193, "pct": 7.8, "avg": 54.7}},
    "大盤跌破60日均線 ＋ 近3日向上跳空缺口 ＋ 母子懷抱(低檔)剛形成": {"10": {"n": 119, "moonshotN": 4, "pct": 3.4, "avg": 45.5}, "20": {"n": 119, "moonshotN": 17, "pct": 14.3, "avg": 43.9}},
    "近20日強於大盤≥10% ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1853, "moonshotN": 92, "pct": 5.0, "avg": 50.6}, "20": {"n": 1853, "moonshotN": 180, "pct": 9.7, "avg": 54.0}},
    "MACD近3日內黃金交叉 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 498, "moonshotN": 24, "pct": 4.8, "avg": 41.1}, "20": {"n": 498, "moonshotN": 37, "pct": 7.4, "avg": 50.4}},
    "布林通道高檔(≥80%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3441, "moonshotN": 159, "pct": 4.6, "avg": 53.8}, "20": {"n": 3441, "moonshotN": 278, "pct": 8.1, "avg": 55.9}},
    "相對強弱為正(強於大盤) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3995, "moonshotN": 182, "pct": 4.6, "avg": 53.8}, "20": {"n": 3995, "moonshotN": 364, "pct": 9.1, "avg": 53.4}},
    "近20日強於大盤≥10% ＋ 量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3404, "moonshotN": 158, "pct": 4.6, "avg": 53.9}, "20": {"n": 3404, "moonshotN": 273, "pct": 8.0, "avg": 56.2}},
    "量能斜率轉強(近5日均量>近10日均量20%以上) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2906, "moonshotN": 135, "pct": 4.6, "avg": 54.3}, "20": {"n": 2906, "moonshotN": 243, "pct": 8.4, "avg": 57.3}},
    "近1季財報EPS低於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2084, "moonshotN": 94, "pct": 4.5, "avg": 59.5}, "20": {"n": 2084, "moonshotN": 187, "pct": 9.0, "avg": 50.2}},
    "OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 4001, "moonshotN": 182, "pct": 4.5, "avg": 53.8}, "20": {"n": 4001, "moonshotN": 366, "pct": 9.1, "avg": 53.3}},
    "多方力道≥80 ＋ 近1季財報EPS優於預期 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3696, "moonshotN": 165, "pct": 4.5, "avg": 46.2}, "20": {"n": 3696, "moonshotN": 363, "pct": 9.8, "avg": 50.5}},
    "強勢突破盤 ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2627, "moonshotN": 119, "pct": 4.5, "avg": 58.4}, "20": {"n": 2627, "moonshotN": 212, "pct": 8.1, "avg": 55.6}},
    "布林通道高檔(≥80%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 6579, "moonshotN": 297, "pct": 4.5, "avg": 53.1}, "20": {"n": 6579, "moonshotN": 607, "pct": 9.2, "avg": 54.0}},
    "布林通道高檔(≥80%) ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 7115, "moonshotN": 309, "pct": 4.3, "avg": 48.8}, "20": {"n": 7115, "moonshotN": 650, "pct": 9.1, "avg": 53.1}},
    "回後買上漲全通過 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 1543, "moonshotN": 67, "pct": 4.3, "avg": 50.9}, "20": {"n": 1543, "moonshotN": 144, "pct": 9.3, "avg": 52.5}},
    "半年強勢(6-1月勝大盤≥10%) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 2043, "moonshotN": 87, "pct": 4.3, "avg": 49.9}, "20": {"n": 2043, "moonshotN": 212, "pct": 10.4, "avg": 50.8}},
    "均線多頭排列(5>20>60且站上月線) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": {"10": {"n": 3563, "moonshotN": 149, "pct": 4.2, "avg": 53.5}, "20": {"n": 3563, "moonshotN": 328, "pct": 9.2, "avg": 52.4}},

    "目標價上檔空間≥40% ＋ 中期強勢(12-1月勝大盤≥20%)": {"10": {"n": 2845, "moonshotN": 48, "pct": 1.7, "avg": 44.6}, "20": {"n": 2845, "moonshotN": 156, "pct": 5.5, "avg": 42.5}},
}
BT_HIT_SHOW = 3   # 摘要表每類最多顯示幾個編號，其餘以「+N」表示

# ── 大盤狀態分組回測（2026-11-03 重算：合併七輪全美股三年六段回測（合計約 310 萬筆，同一天同一檔重複的只算一次），20日超額報酬）：每個清單組合在四種大盤狀態下的 [筆數, 勝率%, 同日超額%, t(依日)]，
#    依序為 ①多頭（SPY站上月線與季線）②多頭回檔（跌破月線、守季線）③空頭反彈（站上月線、季線下）④空頭（跌破月線與季線）；樣本<30筆為 None
REGIME_STATS = {
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 近1季財報EPS大幅優於預期(≥10%)": [[27916, 54.9, 1.43, 6.12], [3675, 52.7, -0.41, 1.53], [922, 62.4, 5.26, 4.11], [4419, 60.4, 2.48, 7.6]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 近20日強於大盤≥10%": [[23184, 53.7, 2.36, 9.02], [3645, 48.1, -1.25, 0.8], [631, 66.1, 7.06, 5.39], [3432, 54.7, 1.75, 4.16]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 布林通道收窄(寬度近半年最低20%) ＋ 近1季財報EPS大幅優於預期(≥10%)": [[18529, 52.6, 0.85, 3.91], [3715, 56.3, 1.57, 3.3], [299, 62.5, 4.8, 2.73], [2690, 62.8, 3.02, 5.52]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 量能斜率轉弱(近5日均量<近10日均量20%以上)": [[7463, 54.2, 1.14, 4.05], [839, 54.5, -0.01, 1.44], [159, 56.0, 1.41, 1.33], [1320, 64.1, 2.57, 1.11]],
    "創52週新高 ＋ 大盤站上20日均線 ＋ 近20日強於大盤≥10%": [[21699, 51.2, 1.46, 7.13], None, [328, 57.9, 1.24, -1.4], None],
    "漲時量≥跌時量1.5倍(近20日) ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 高特有波動(年化≥60%)": [[9568, 53.3, 3.15, 8.85], [1642, 52.0, 1.17, 2.43], [209, 76.6, 16.07, 3.87], [1071, 54.2, 2.77, 2.73]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 布林通道高檔(≥80%) ＋ 高Beta(>1.5)": [[25906, 53.1, 1.61, 6.05], [1718, 45.9, -2.1, -0.75], [602, 74.1, 10.85, 5.42], [1117, 50.0, 1.33, 2.36]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 所屬類股近6個月弱於大盤 ＋ 近1季財報EPS優於預期": [[50289, 54.3, 1.24, 9.36], [9916, 59.5, 1.51, 5.98], [1378, 64.7, 6.79, 4.43], [10745, 62.2, 3.48, 7.05]],
    "夜星剛形成 ＋ 相對強弱為負(弱於大盤) ＋ 近1季均價YoY為正": [[60, 51.7, -0.06, 0.37], None, None, None],
    "大盤站上20日均線 ＋ 大盤跌破60日均線 ＋ 爆量(≥2倍均量)": [None, None, [509, 68.2, 1.46, 0.69], None],
    "型態剛形成(剛突破) ＋ 夜星剛形成 ＋ 大盤跌破60日均線": [None, None, None, [275, 64.0, 5.92, 1.69]],
    "夜星剛形成 ＋ 大盤跌破60日均線": [None, None, None, [275, 64.0, 5.92, 1.69]],
    "型態成形中 ＋ 夜星剛形成 ＋ 大盤跌破60日均線": [None, None, None, [275, 64.0, 5.92, 1.69]],
    "型態突破確認 ＋ 夜星剛形成 ＋ 大盤跌破60日均線": [None, None, None, [275, 64.0, 5.92, 1.69]],
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成 ＋ 近1季均價YoY為正": [[133, 48.1, -0.92, 0.24], [38, 47.4, -3.78, -2.4], None, [48, 68.8, 11.89, 1.6]],
    "夜星剛形成 ＋ 大盤跌破20日均線 ＋ 大盤跌破60日均線": [None, None, None, [275, 64.0, 5.92, 1.69]],
    "KDJ近3日內黃金交叉 ＋ 大盤跌破60日均線 ＋ 母子懷抱(低檔)剛形成": [None, None, None, [438, 54.6, 2.85, 1.62]],
    "大盤跌破60日均線 ＋ 相對強弱為正(強於大盤) ＋ 突破飆股大量黑K最高點剛形成": [None, None, None, [337, 59.6, 1.16, 0.9]],
    "型態剛形成(剛突破) ＋ 夜星剛形成 ＋ 相對強弱為負(弱於大盤)": [[313, 51.1, -0.13, 0.47], [57, 49.1, 0.8, 0.44], None, [51, 62.7, 7.87, 1.08]],
    "型態成形中 ＋ 夜星剛形成 ＋ 相對強弱為負(弱於大盤)": [[313, 51.1, -0.13, 0.47], [57, 49.1, 0.8, 0.44], None, [51, 62.7, 7.87, 1.08]],
    "型態突破確認 ＋ 夜星剛形成 ＋ 相對強弱為負(弱於大盤)": [[313, 51.1, -0.13, 0.47], [57, 49.1, 0.8, 0.44], None, [51, 62.7, 7.87, 1.08]],
    "夜星剛形成 ＋ 相對強弱為負(弱於大盤)": [[313, 51.1, -0.13, 0.47], [57, 49.1, 0.8, 0.44], None, [51, 62.7, 7.87, 1.08]],
    "大盤跌破20日均線 ＋ 大盤跌破60日均線 ＋ 突破飆股大量黑K最高點剛形成": [None, None, None, [358, 58.4, 0.9, 0.7]],
    "夜星剛形成 ＋ 近1季乖離度為負(股價超前營收) ＋ 近1季均價YoY為正": [[153, 43.1, -0.76, 0.17], [40, 47.5, -2.54, -2.5], None, [56, 71.4, 12.37, 3.12]],
    "型態突破確認 ＋ 大盤跌破60日均線 ＋ 突破飆股大量黑K最高點剛形成": [None, None, None, [358, 58.4, 0.9, 0.7]],
    "大盤站上20日均線 ＋ 大盤跌破60日均線 ＋ 突破ABC修正下降切線剛形成": [None, None, [360, 60.6, 1.02, 1.21], None],
    "複式頭肩底剛形成 ＋ 近1季乖離度為正(營收優於股價) ＋ 近1季均價YoY為正": [[101, 50.5, 0.5, 0.85], None, None, None],
    "K線橫盤的突破剛形成 ＋ 大盤站上20日均線 ＋ 突破飆股大量黑K最高點剛形成": [[563, 52.9, 0.63, 0.96], None, None, None],
    "布林通道低檔(≤20%) ＋ 爆量(≥1.5倍均量) ＋ 相對強弱為正(強於大盤)": [[208, 47.1, 0.11, 0.02], [288, 58.0, 0.71, 0.67], None, [1753, 71.5, -0.08, -0.86]],
    "夜星剛形成 ＋ 爆量(≥1.5倍均量) ＋ 近1季均價YoY為正": [[36, 47.2, -1.47, -0.93], None, None, None],
    "型態突破確認 ＋ 夜星剛形成 ＋ 爆量(≥1.5倍均量)": [[215, 42.8, -2.0, -1.87], [54, 48.1, 1.08, -0.74], None, [48, 66.7, 2.83, 0.48]],
    "夜星剛形成 ＋ 爆量(≥1.5倍均量)": [[215, 42.8, -2.0, -1.87], [54, 48.1, 1.08, -0.74], None, [48, 66.7, 2.83, 0.48]],
    "型態剛形成(剛突破) ＋ 夜星剛形成 ＋ 爆量(≥1.5倍均量)": [[215, 42.8, -2.0, -1.87], [54, 48.1, 1.08, -0.74], None, [48, 66.7, 2.83, 0.48]],
    "型態成形中 ＋ 夜星剛形成 ＋ 爆量(≥1.5倍均量)": [[215, 42.8, -2.0, -1.87], [54, 48.1, 1.08, -0.74], None, [48, 66.7, 2.83, 0.48]],
    "夜星剛形成 ＋ 布林通道低檔(≤20%) ＋ 近1季均價YoY為正": [None, None, None, None],
    "夜星剛形成 ＋ 大盤站上20日均線 ＋ 相對強弱為正(強於大盤)": [[780, 49.0, 0.86, 1.15], None, None, None],
    "夜星剛形成 ＋ 大盤跌破60日均線 ＋ 布林通道低檔(≤20%)": [None, None, None, [42, 57.1, 1.59, -0.12]],
    "大盤站上60日均線 ＋ 布林通道低檔(≤20%) ＋ 母子懷抱(高檔)剛形成": [[244, 50.4, 0.74, 1.02], [80, 55.0, 2.54, 0.1], None, None],
    "KDJ近3日內黃金交叉 ＋ 夜星剛形成 ＋ 大盤站上20日均線": [[352, 52.8, 1.73, 0.68], None, None, None],
    "夜星剛形成 ＋ 大盤跌破20日均線 ＋ 布林通道低檔(≤20%)": [None, [33, 63.6, 5.71, 1.04], None, [42, 57.1, 1.59, -0.12]],
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成 ＋ 近1季乖離度為負(股價超前營收)": [[103, 46.6, 0.1, 0.31], [30, 50.0, -2.01, -1.85], None, [47, 72.3, 12.92, 2.05]],
    "KDJ近3日內黃金交叉 ＋ 布林通道低檔(≤20%) ＋ 母子懷抱(高檔)剛形成": [[141, 48.2, 0.33, 0.6], [48, 56.2, 1.23, -0.85], None, [238, 76.9, 4.53, 0.65]],
    "夜星剛形成 ＋ 大盤跌破60日均線 ＋ 近1季均價YoY為正": [None, None, None, [62, 67.7, 10.81, 2.62]],
    "夜星剛形成 ＋ 相對強弱為正(強於大盤) ＋ 近1季乖離度為負(股價超前營收)": [[110, 39.1, -1.05, 0.27], [31, 48.4, -1.83, -1.3], None, [46, 65.2, 9.08, 2.32]],
    "MACD近3日內黃金交叉 ＋ 多方力道≥80 ＋ 突破ABC修正下降切線剛形成": [[153, 54.9, 1.29, 0.43], None, None, None],
    "大盤站上20日均線 ＋ 晨星剛形成 ＋ 爆量(≥1.5倍均量)": [[404, 50.5, 1.38, 0.98], None, None, None],
    "多方力道≥65 ＋ 爆量(≥2倍均量) ＋ 突破ABC修正下降切線剛形成": [[325, 50.5, 0.76, 0.16], [77, 49.4, -0.64, -0.88], None, None],
    "多方力道≥80 ＋ 爆量(≥1.5倍均量) ＋ 突破ABC修正下降切線剛形成": [[285, 52.3, 1.72, 1.63], [50, 46.0, -1.83, 0.04], None, None],
    "晨星剛形成 ＋ 爆量(≥1.5倍均量) ＋ 近1季均價YoY為正": [[63, 55.6, 2.9, -0.42], [41, 53.7, -1.35, -0.49], None, None],
    "突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成 ＋ 近1季乖離度為負(股價超前營收)": [[62, 45.2, -1.24, -1.82], None, None, None],
    "大盤站上60日均線 ＋ 晨星剛形成 ＋ 爆量(≥1.5倍均量)": [[404, 50.5, 1.38, 0.98], [175, 56.6, 1.12, 2.24], None, None],
    "突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成 ＋ 近1季均價YoY為正": [[78, 39.7, -1.67, -2.56], None, None, None],
    "強勢突破盤 ＋ 爆量(≥2倍均量) ＋ 突破ABC修正下降切線剛形成": [[423, 49.6, 0.47, 0.68], [75, 48.0, -0.75, -1.35], None, [47, 53.2, -1.05, -0.24]],
    "爆量(≥2倍均量) ＋ 突破ABC修正下降切線剛形成 ＋ 近1季乖離度為正(營收優於股價)": [[121, 51.2, 1.38, 1.3], [32, 75.0, 7.98, 2.33], None, None],
    "多方力道≥80 ＋ 爆量(≥2倍均量) ＋ 突破飆股大量黑K最高點剛形成": [[193, 56.5, 2.64, 1.38], [35, 57.1, -3.28, -1.08], None, None],
    "多方力道≥65 ＋ 突破ABC修正下降切線剛形成 ＋ 突破飆股大量黑K最高點剛形成": [[160, 50.0, -1.02, -1.34], [32, 53.1, 1.69, 0.57], None, None],
    "K線橫盤的突破剛形成 ＋ 大盤跌破20日均線 ＋ 突破ABC修正下降切線剛形成": [None, [151, 58.3, 2.41, -0.23], None, [87, 55.2, -1.2, -1.88]],
    "回後買上漲全通過 ＋ 多方力道≥80 ＋ 突破飆股大量黑K最高點剛形成": [[252, 49.6, 0.83, 0.05], [36, 52.8, -1.94, -1.15], None, None],
    "K線橫盤的突破剛形成 ＋ 圓弧底剛形成 ＋ 爆量(≥2倍均量)": [[177, 47.5, -0.36, -0.34], [30, 56.7, -0.74, 0.13], None, None],
    "KDJ近3日內死亡交叉 ＋ 夜星剛形成 ＋ 大盤跌破60日均線": [None, None, None, [185, 62.7, 6.1, 1.02]],
    "地量(≤0.5倍均量) ＋ 多方力道≥80 ＋ 量能區間高檔(≥90百分位)": [[155, 54.2, 13.85, 3.29], None, None, None],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線": [None, None, [5356, 62.8, 2.94, 4.75], [41389, 58.3, 1.92, 8.94]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": [None, None, [2374, 64.6, 4.79, 5.86], [18042, 59.3, 2.29, 7.88]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 近1季財報EPS優於預期": [None, None, [3667, 64.1, 3.56, 4.99], [28033, 59.1, 1.88, 7.54]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 布林通道低檔(≤20%)": [None, None, [258, 72.9, 4.45, 2.2], [14252, 59.7, 2.18, 7.25]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 近1季財報EPS優於預期": [[41111, 54.7, 1.06, 5.35], [5270, 54.1, -0.28, 1.71], [1310, 62.1, 3.65, 3.7], [6656, 60.7, 2.14, 8.87]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破20日均線 ＋ 大盤跌破60日均線": [None, None, None, [41389, 58.3, 1.92, 8.94]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破20日均線 ＋ 布林通道低檔(≤20%)": [None, [8224, 57.7, 1.74, 4.84], None, [14252, 59.7, 2.18, 7.25]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 相對強弱為負(弱於大盤)": [None, None, [2350, 60.3, 0.76, 1.21], [23761, 58.1, 2.15, 8.11]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%)": [[56483, 53.8, 1.04, 6.38], [7431, 51.7, -0.62, 0.33], [1900, 59.2, 2.26, 4.18], [9921, 58.7, 2.15, 7.72]],
    "大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": [None, None, [8717, 62.2, 1.39, 5.34], [60590, 57.1, 0.41, 4.53]],
    "大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 量能區間高檔(≥90百分位)": [None, None, [1083, 66.3, 1.37, 2.74], [10843, 57.7, 0.97, 5.3]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破20日均線 ＋ 相對強弱為負(弱於大盤)": [None, [16103, 55.5, 1.25, 3.66], None, [23761, 58.1, 2.15, 8.11]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 近5日跌幅≥8%(短線超跌)": [None, None, [164, 67.1, 4.53, 0.9], [6555, 58.5, 3.62, 5.67]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 相對強弱為正(強於大盤)": [None, None, [3006, 64.8, 4.65, 5.64], [17628, 58.5, 1.62, 6.03]],
    "大盤跌破60日均線 ＋ 近1季財報EPS優於預期 ＋ 量能區間高檔(≥90百分位)": [None, None, [1957, 66.0, 0.15, 0.34], [21172, 57.1, 0.31, 2.8]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 大盤跌破60日均線": [None, None, [3713, 61.3, 2.23, 3.75], [30643, 58.8, 1.9, 7.76]],
    "大盤跌破20日均線 ＋ 相對強弱為負(弱於大盤) ＋ 近1季財報EPS大幅優於預期(≥10%)": [None, [24034, 56.8, 0.97, 5.64], None, [31124, 58.4, 0.91, 4.49]],
    "大盤跌破20日均線 ＋ 大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": [None, None, None, [60590, 57.1, 0.41, 4.53]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 近1季財報EPS低於預期": [None, None, [1338, 60.5, 1.98, 1.97], [9229, 60.1, 2.52, 8.14]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 量能區間高檔(≥90百分位)": [[7933, 54.8, 2.11, 5.95], [1333, 48.8, -1.57, 0.35], [234, 64.5, 1.15, 0.94], [1734, 57.4, 2.2, 2.39]],
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[2248, 55.6, 4.52, 5.98], [194, 55.2, 2.52, 1.15], None, [155, 45.2, -0.2, -0.18]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破20日均線 ＋ 近1季財報EPS低於預期": [None, [6387, 49.2, -0.4, -0.06], None, [9229, 60.1, 2.52, 8.14]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [None, None, [629, 62.5, 1.6, 2.51], [5721, 58.6, 1.31, 0.31]],
    "大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [None, None, [1023, 63.5, 1.51, 3.72], [8757, 60.7, 0.35, 2.48]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": [None, None, [2840, 62.2, 2.77, 4.68], [23172, 59.1, 1.4, 6.23]],
    "大盤跌破60日均線 ＋ 相對強弱為負(弱於大盤) ＋ 量能區間高檔(≥90百分位)": [None, None, [1700, 64.9, -0.93, -2.61], [18345, 57.7, 0.4, 1.66]],
    "大盤跌破60日均線 ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [None, None, [684, 54.5, 1.9, 4.23], [7348, 59.7, 0.58, 3.38]],
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%) ＋ 近20日財報跳空上漲": [[2634, 58.6, 4.63, 5.32], [204, 56.4, 3.62, -0.26], None, [218, 53.2, 3.87, 0.2]],
    "KDJ近3日內黃金交叉 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線": [None, None, [1685, 66.7, 4.25, 2.84], [12200, 58.4, 1.97, 4.76]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破20日均線 ＋ 近5日跌幅≥8%(短線超跌)": [None, [3671, 52.7, 0.95, 1.42], None, [6555, 58.5, 3.62, 5.67]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 布林通道低檔(≤20%) ＋ 近1季財報EPS優於預期": [[16485, 51.6, 0.5, 1.71], [5713, 60.3, 2.15, 5.23], [153, 73.2, 4.42, 3.1], [9702, 60.3, 2.21, 7.01]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 近20日財報跳空上漲": [[2915, 59.3, 4.47, 5.37], [203, 52.7, 1.15, -0.73], [54, 81.5, 5.03, 1.79], [249, 52.2, 3.04, 0.39]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 大盤站上20日均線 ＋ 近1季財報EPS大幅優於預期(≥10%)": [[87116, 54.3, 0.52, 5.33], None, [3064, 64.6, 2.27, 3.38], None],
    "半年強勢(6-1月勝大盤≥10%) ＋ 近5日跌幅≥8%(短線超跌) ＋ 量能區間高檔(≥90百分位)": [[3242, 48.1, 0.49, 2.78], [948, 55.7, 0.68, 2.89], [89, 65.2, 5.25, 2.08], [2621, 58.4, 2.35, 5.06]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 布林通道低檔(≤20%) ＋ 相對強弱為負(弱於大盤)": [[23834, 51.0, 0.51, 2.82], [7706, 57.9, 1.71, 4.67], [241, 72.2, 3.69, 1.03], [12222, 58.5, 2.22, 6.81]],
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[4689, 56.2, 4.55, 8.81], [500, 50.4, -1.2, -0.14], [39, 56.4, -2.8, -2.04], [317, 47.0, 0.35, -1.62]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 大盤跌破20日均線 ＋ 布林通道低檔(≤20%)": [None, [10354, 57.9, 1.32, 4.14], None, [19268, 60.8, 1.25, 4.74]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 近20日強於大盤≥10%": [None, None, [1108, 71.2, 9.67, 7.12], [5949, 55.9, 1.94, 4.45]],
    "大盤跌破60日均線 ＋ 相對強弱為負(弱於大盤) ＋ 近1季財報EPS大幅優於預期(≥10%)": [None, None, [4224, 60.5, 0.09, 0.24], [31124, 58.4, 0.91, 4.49]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 布林通道低檔(≤20%)": [[24326, 51.0, 0.5, 2.85], [8224, 57.7, 1.74, 4.84], [258, 72.9, 4.45, 2.2], [14252, 59.7, 2.18, 7.25]],
    "短線過熱(高於月線≥20%) ＋ 距52週高點≤5% ＋ 近20日財報跳空上漲": [[1838, 57.7, 3.25, 4.61], [131, 48.9, 0.72, -0.38], None, [125, 51.2, 2.53, 1.35]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 多方力道≥65": [[28598, 55.0, 1.81, 7.7], [3285, 50.7, -0.58, -0.07], [368, 53.5, 1.18, 0.69], [2332, 49.0, 0.8, -1.08]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 布林通道低檔(≤20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[5251, 51.0, 0.56, 2.27], [1490, 59.4, 1.22, 2.74], [117, 72.6, 3.53, 2.49], [2614, 58.1, 1.39, 1.46]],
    "NR7窄幅日(近7日振幅最小) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線": [None, None, [974, 61.9, 2.44, 1.69], [5877, 57.9, 1.95, 4.69]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破20日均線": [None, [31439, 53.7, 0.33, 1.76], None, [41389, 58.3, 1.92, 8.94]],
    "大盤跌破20日均線 ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [None, [6599, 58.4, 0.35, 0.73], None, [8757, 60.7, 0.35, 2.48]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 布林通道低檔(≤20%)": [[2041, 54.8, 0.73, 3.18], [594, 55.2, 0.58, 2.02], None, [1869, 65.9, 2.99, 4.62]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[8052, 54.4, 1.62, 4.55], [1006, 50.7, -0.59, 0.24], [246, 60.2, 1.5, 1.11], [1359, 57.4, 1.53, 0.09]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破60日均線 ＋ 量能區間高檔(≥90百分位)": [None, None, [617, 66.1, 2.84, 2.4], [6971, 55.7, 1.77, 4.65]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤跌破20日均線 ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [None, [4238, 56.1, 0.39, 2.3], None, [5721, 58.6, 1.31, 0.31]],
    "大盤跌破60日均線 ＋ 近1季財報EPS低於預期 ＋ 近5日跌幅≥8%(短線超跌)": [None, None, [277, 57.4, -0.97, -1.41], [5844, 60.7, 1.66, 3.53]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 布林通道低檔(≤20%)": [[16585, 49.7, 0.39, 2.89], [5590, 58.0, 1.82, 4.1], [166, 69.9, 4.04, 3.19], [10667, 59.6, 2.14, 5.95]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[830, 54.0, 6.82, 5.47], [115, 47.8, -1.55, -0.44], None, [71, 45.1, -4.17, -1.78]],
    "多方力道≥80 ＋ 近5日跌幅≥8%(短線超跌) ＋ 量能區間高檔(≥90百分位)": [[175, 54.9, 9.2, 2.03], [39, 53.8, 5.12, 0.67], None, None],
    "中期強勢(12-1月勝大盤≥20%) ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[1544, 54.3, 6.05, 5.67], [191, 39.8, -4.96, -1.48], [33, 69.7, 10.14, 0.53], [119, 49.6, 0.03, -0.09]],
    "KDJ近3日內死亡交叉 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[662, 56.6, 6.32, 5.05], [90, 31.1, -7.47, -1.78], None, [54, 46.3, -0.62, -0.19]],
    "回後買上漲全通過 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[1149, 53.1, 5.29, 4.72], [153, 40.5, -2.48, -1.42], None, [100, 41.0, -1.94, -2.0]],
    "KDJ近3日內死亡交叉 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": [[1320, 54.5, 5.26, 5.48], [147, 38.1, -6.69, -0.71], None, [91, 58.2, 3.57, 1.05]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS大幅優於預期(≥10%)": [[2744, 53.4, 4.57, 4.65], [281, 43.1, -4.24, 0.66], [58, 81.0, 21.51, 3.86], [159, 47.2, 0.78, 1.18]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[1942, 53.2, 4.59, 5.11], [238, 43.3, -2.23, 0.59], [32, 75.0, 7.31, 0.74], [134, 44.8, -1.16, -1.15]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": [[3795, 55.3, 5.81, 8.78], [328, 44.2, -2.6, 0.82], [64, 67.2, 11.85, 3.19], [242, 53.7, 2.81, 1.09]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[1479, 54.4, 5.53, 5.23], [165, 52.1, 1.31, 0.63], None, [119, 43.7, -1.83, -1.57]],
    "多方力道≥80 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[1006, 54.4, 5.54, 4.05], [139, 48.2, -1.69, -1.36], None, [73, 42.5, -3.12, -1.04]],
    "KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[864, 55.2, 6.25, 5.61], [130, 36.9, -6.86, -1.39], None, [67, 50.7, 0.86, -0.66]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[1851, 54.6, 5.37, 5.94], [151, 41.7, -2.77, 0.36], [48, 75.0, 9.33, 0.54], [103, 48.5, 1.31, 0.45]],
    "大盤站上20日均線 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[2008, 51.5, 3.83, 4.16], None, [39, 71.8, 10.06, 1.24], None],
    "KDJ近3日內黃金交叉 ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": [[1447, 50.6, 2.5, 3.42], [200, 42.5, -2.4, 0.12], None, [123, 53.7, 3.34, 0.08]],
    "多方力道≥80 ＋ 母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%)": [[108, 48.1, 6.63, 2.19], None, None, None],
    "KDJ近3日內死亡交叉 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[356, 56.5, 6.84, 3.74], [52, 36.5, -6.89, -1.89], None, [32, 34.4, -4.14, -1.03]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[2002, 53.8, 5.39, 6.35], [258, 41.9, -3.1, -0.27], [34, 73.5, 6.27, 0.14], [148, 48.0, -1.92, -1.88]],
    "大盤站上20日均線 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[3585, 52.4, 3.83, 6.04], None, [61, 72.1, 8.31, 0.75], None],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[2672, 55.5, 5.55, 7.33], [275, 47.3, -0.73, -1.06], [46, 67.4, 3.28, -0.88], [193, 49.7, 0.95, -0.34]],
    "KDJ近3日內黃金交叉 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[1382, 52.6, 3.84, 3.61], [207, 50.7, 1.41, 1.22], None, [116, 41.4, -2.84, -2.07]],
    "KDJ近3日內黃金交叉 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": [[1549, 53.8, 4.2, 5.9], [161, 40.4, -4.61, -0.77], None, [98, 48.0, 0.98, -0.25]],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[1853, 52.7, 3.71, 4.76], [287, 49.8, 0.0, 0.75], None, [181, 44.8, -2.5, -2.96]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[5024, 52.7, 4.18, 7.26], None, [90, 73.3, 12.23, 2.75], None],
    "中期強勢(12-1月勝大盤≥20%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[4196, 54.3, 5.13, 7.59], [444, 43.0, -2.98, 0.49], [65, 69.2, 12.64, 1.7], [270, 49.6, 1.11, 0.16]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": [[5024, 52.7, 4.18, 7.26], [540, 41.1, -4.41, -0.14], [90, 73.3, 12.23, 2.75], [343, 50.7, 1.54, 0.09]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[5010, 52.8, 4.25, 7.33], [538, 41.3, -4.28, -0.09], [87, 74.7, 13.18, 2.95], [339, 51.3, 1.92, 0.21]],
    "多方力道≥80 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[1944, 55.5, 5.44, 5.65], [245, 46.1, -2.68, -1.75], None, [137, 48.9, 1.3, -0.05]],
    "爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[2255, 53.6, 4.51, 5.95], [301, 45.2, -2.57, -1.63], [42, 81.0, 11.57, 3.38], [196, 45.9, -0.27, -0.48]],
    "KDJ近3日內黃金交叉 ＋ 多方力道≥80 ＋ 短線過熱(高於月線≥20%)": [[1979, 55.1, 4.35, 5.69], [257, 51.4, -0.55, -0.55], None, [140, 45.7, -1.92, -2.36]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[4935, 52.9, 4.34, 7.49], [530, 41.9, -4.12, 0.05], [86, 74.4, 13.17, 2.96], [337, 51.6, 2.11, 0.32]],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": [[3168, 52.9, 3.33, 5.4], [404, 48.8, -0.79, 0.29], [46, 54.3, 6.93, -0.24], [259, 45.6, -1.47, -2.99]],
    "爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[3585, 52.4, 3.83, 6.04], [460, 45.0, -2.23, -0.58], [61, 72.1, 8.31, 0.75], [310, 46.1, -1.01, -1.29]],
    "KDJ近3日內黃金交叉 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[3164, 52.9, 3.35, 5.43], [402, 49.0, -0.6, 0.33], [46, 54.3, 6.93, -0.24], [257, 45.9, -1.16, -2.6]],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[3139, 53.1, 3.43, 5.52], [397, 48.9, -0.59, 0.25], [44, 56.8, 7.94, -0.11], [254, 46.1, -0.93, -2.41]],
    "爆量(≥1.5倍均量) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[3577, 52.4, 3.85, 6.08], [460, 45.0, -2.23, -0.58], [60, 71.7, 8.48, 0.76], [305, 46.9, -0.59, -1.21]],
    "OBV能量潮創60日新高 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[2316, 52.4, 3.53, 4.22], [327, 45.6, -1.58, -0.68], [37, 62.2, 6.94, 0.52], [177, 51.4, 1.57, 0.05]],
    "均線多頭排列(5>20>60且站上月線) ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[1502, 52.1, 3.7, 3.74], [213, 46.9, -1.79, -0.91], None, [110, 48.2, -0.97, -0.18]],
    "大盤跌破60日均線 ＋ 布林通道收窄(寬度近半年最低20%) ＋ 母子懷抱(低檔)剛形成": [None, None, None, [110, 59.1, 7.23, 2.05]],
    "KDJ近3日內黃金交叉 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[3168, 52.9, 3.33, 5.4], None, [46, 54.3, 6.93, -0.24], None],
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[3267, 54.0, 5.05, 6.08], [341, 44.0, -4.26, 0.88], [61, 82.0, 20.55, 3.68], [198, 52.0, 2.75, 2.27]],
    "KDJ近3日內黃金交叉 ＋ 多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[2710, 53.2, 3.71, 5.19], [344, 49.7, -0.45, -0.02], None, [200, 46.5, -1.03, -2.07]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[4363, 53.4, 4.55, 7.71], [484, 41.5, -4.01, 0.32], [50, 68.0, 4.88, 0.05], [283, 52.7, 2.26, 0.38]],
    "爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[3527, 52.5, 3.9, 6.12], [455, 44.8, -2.25, -0.6], [58, 72.4, 8.81, 0.67], [297, 47.1, -0.35, -1.08]],
    "回後買上漲全通過 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[1083, 52.4, 4.73, 3.75], [150, 40.0, -3.04, -1.18], None, [98, 41.8, -2.81, -2.82]],
    "布林通道高檔(≥80%) ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[3553, 52.3, 3.8, 5.91], [453, 45.7, -1.92, -0.36], [61, 72.1, 8.31, 0.75], [307, 45.9, -1.02, -1.39]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[1499, 50.0, 3.53, 4.62], [212, 36.8, -5.42, -0.46], [35, 74.3, 12.65, 1.44], [141, 53.9, 2.5, 0.48]],
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[1941, 51.6, 3.52, 3.96], [280, 48.2, -1.05, -0.62], [39, 71.8, 10.06, 1.24], [186, 41.4, -3.48, -2.66]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": [[2432, 54.6, 4.41, 6.43], [271, 48.7, -0.46, 0.01], [33, 57.6, 11.93, 0.64], [175, 48.0, 0.53, -0.71]],
    "KDJ近3日內死亡交叉 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[2718, 54.5, 4.7, 6.51], None, [35, 54.3, 4.57, 0.57], None],
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[4681, 51.9, 3.52, 6.35], None, [69, 71.0, 4.43, -0.63], None],
    "中期強勢(12-1月勝大盤≥20%) ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[4733, 52.7, 4.11, 6.95], [504, 39.9, -4.93, -0.76], [89, 73.0, 12.26, 2.77], [306, 50.3, 0.86, -0.38]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[3058, 53.6, 4.27, 5.44], [392, 46.4, -1.66, -0.91], [53, 67.9, 6.44, 0.2], [236, 48.3, 0.42, -0.49]],
    "KDJ近3日內黃金交叉 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[2713, 54.2, 4.0, 5.4], [332, 50.9, 0.24, 0.05], None, [209, 46.9, -2.29, -3.2]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[5024, 52.7, 4.18, 7.26], [540, 41.1, -4.41, -0.14], None, None],
    "爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[2944, 52.4, 3.62, 5.5], [386, 45.9, -2.03, -1.09], [45, 68.9, 5.69, 0.56], [267, 44.2, -2.21, -2.54]],
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[1262, 52.9, 4.43, 4.03], [183, 49.2, -1.11, -1.59], None, [121, 41.3, -2.07, -1.4]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[1703, 52.7, 4.01, 3.91], [244, 49.6, -0.19, -0.17], [36, 69.4, 9.26, 1.05], [143, 43.4, -2.47, -2.04]],
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[5299, 51.7, 3.7, 6.82], None, [106, 64.2, 2.05, -0.64], None],
    "多方力道≥65 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[1585, 51.7, 4.22, 3.69], [219, 48.9, -0.7, -0.65], None, [135, 43.0, -2.28, -1.85]],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[1528, 52.8, 3.16, 4.5], [220, 52.3, 1.98, 1.44], None, [138, 42.8, -3.68, -2.5]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%)": [[2037, 57.3, 6.27, 7.97], [211, 47.9, -2.97, -1.4], None, [130, 54.6, 1.98, 1.34]],
    "KDJ近3日內黃金交叉 ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[3029, 52.7, 3.08, 4.84], [387, 49.1, -0.64, 0.42], [44, 56.8, 9.13, 0.03], [248, 45.2, -1.62, -2.94]],
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[2008, 51.5, 3.83, 4.16], [284, 48.2, -1.02, -0.59], [39, 71.8, 10.06, 1.24], [190, 41.1, -3.64, -2.73]],
    "爆量(≥2倍均量) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[2003, 51.5, 3.85, 4.23], [284, 48.2, -1.02, -0.59], [39, 71.8, 10.06, 1.24], [186, 41.9, -3.07, -2.55]],
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[1970, 51.8, 3.89, 4.15], [280, 47.9, -1.05, -0.61], [37, 73.0, 10.66, 1.14], [182, 41.8, -2.76, -2.31]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 強勢突破盤 ＋ 短線過熱(高於月線≥20%)": [[2646, 53.7, 4.51, 5.84], [295, 39.7, -4.01, -0.16], [54, 72.2, 8.74, 0.79], [173, 50.9, 1.37, 0.61]],
    "KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[688, 54.8, 4.31, 4.06], [69, 49.3, -2.42, -0.12], None, [43, 34.9, -3.13, -1.01]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[3462, 55.0, 5.07, 7.55], [360, 50.0, -0.16, -0.78], [51, 72.5, 2.82, -1.13], [256, 48.8, 0.06, -1.58]],
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[1860, 51.8, 3.72, 3.91], [270, 47.8, -1.02, -0.53], [34, 70.6, 9.62, 1.18], [180, 41.1, -3.79, -2.74]],
    "多方力道≥65 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[2930, 52.9, 4.19, 5.78], [374, 45.2, -2.07, -1.0], [34, 64.7, 2.42, -0.43], [234, 47.9, 0.33, -0.58]],
    "MACD近3日內黃金交叉 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": [[552, 48.6, 1.4, 1.47], [79, 41.8, -3.3, -0.41], None, [43, 51.2, -1.35, 0.36]],
    "KDJ近3日內死亡交叉 ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": [[1252, 54.9, 4.17, 4.87], [188, 40.4, -6.12, -0.87], None, [104, 61.5, 6.12, 1.37]],
    "爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[3186, 51.9, 3.39, 5.34], [428, 45.3, -2.06, -0.98], [58, 70.7, 6.85, 0.61], [291, 46.7, -1.01, -1.3]],
    "多方力道≥80 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 近5日跌幅≥8%(短線超跌)": [[392, 56.6, 5.93, 3.1], [100, 61.0, 4.98, 1.44], None, [62, 58.1, 5.07, 0.78]],
    "KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[1168, 54.6, 6.16, 5.98], [166, 44.0, -3.39, -1.04], None, [109, 46.8, -0.73, -1.42]],
    "OBV能量潮創60日新高 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[1423, 52.4, 3.63, 3.24], [209, 48.8, 0.58, 0.77], None, [122, 46.7, -1.4, -1.74]],
    "KDJ近3日內黃金交叉 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[852, 51.8, 3.63, 2.41], [132, 56.8, 3.57, 1.68], None, [85, 37.6, -4.93, -2.34]],
    "OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[2558, 51.9, 3.1, 4.06], [357, 46.8, -1.07, 0.01], [32, 62.5, 5.55, 0.93], [198, 49.5, 0.25, -1.48]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[3892, 55.3, 5.62, 8.16], [411, 48.4, -0.31, -0.89], [71, 66.2, 0.28, -1.23], [317, 50.2, 1.29, -1.09]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[795, 48.4, 2.96, 2.31], [119, 41.2, -5.28, -1.53], None, [89, 47.2, -1.68, -1.11]],
    "母子懷抱(高檔)剛形成 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[119, 48.7, 6.04, 2.19], None, None, None],
    "大盤站上60日均線 ＋ 母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%)": [[141, 50.4, 5.39, 2.23], None, None, None],
    "中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[2250, 52.2, 4.5, 6.04], [307, 42.7, -2.48, 1.03], [49, 75.5, 7.99, -0.0], [212, 49.1, 0.01, -0.44]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 多方力道≥80 ＋ 短線過熱(高於月線≥20%)": [[3144, 55.0, 5.29, 8.58], [331, 48.3, -1.99, 1.15], None, [201, 57.2, 4.85, 1.17]],
    "布林通道高檔(≥80%) ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[1997, 51.4, 3.82, 4.11], [280, 48.9, -0.65, -0.32], [39, 71.8, 10.06, 1.24], [189, 41.3, -3.46, -2.71]],
    "OBV能量潮創60日新高 ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 短線過熱(高於月線≥20%)": [[2452, 53.6, 4.96, 5.48], [275, 41.5, -3.7, 0.57], [49, 75.5, 21.2, 3.26], [139, 57.6, 4.49, 2.05]],
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[1600, 52.1, 3.74, 3.69], [237, 49.4, -1.26, -0.82], [31, 74.2, 10.63, 1.46], [153, 41.8, -3.43, -2.28]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": [[4323, 53.6, 4.56, 8.34], [467, 41.8, -4.43, 0.3], [50, 74.0, 6.6, 0.28], [286, 55.9, 3.89, 1.69]],
    "KDJ近3日內黃金交叉 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[3168, 52.9, 3.33, 5.4], [404, 48.8, -0.79, 0.29], None, None],
    "KDJ近3日內黃金交叉 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": [[2652, 53.0, 3.63, 5.87], [360, 48.3, -0.77, -0.32], None, [197, 47.7, 0.23, -1.14]],
    "短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[4681, 51.9, 3.52, 6.35], [591, 46.7, -1.92, -1.09], [69, 71.0, 4.43, -0.63], [410, 44.1, -2.15, -3.38]],
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[4674, 51.9, 3.54, 6.37], [591, 46.7, -1.92, -1.09], [69, 71.0, 4.43, -0.63], [406, 44.6, -1.87, -3.28]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 夜星剛形成 ＋ 近20日強於大盤≥10%": [[226, 46.5, 0.65, 0.58], [47, 51.1, 1.43, 0.9], None, [48, 68.8, 7.57, 1.88]],
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[4637, 51.8, 3.47, 6.37], [579, 47.7, -1.48, -0.7], [69, 71.0, 4.43, -0.63], [401, 43.9, -2.35, -3.43]],
    "爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[2524, 52.3, 3.44, 4.49], [323, 49.5, -1.7, -1.37], [44, 75.0, 7.23, 1.06], [222, 42.8, -2.09, -2.0]],
    "均線多頭排列(5>20>60且站上月線) ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[2748, 52.9, 3.86, 5.75], [365, 43.0, -3.16, -1.09], None, [186, 53.8, 2.29, 1.07]],
    "大盤站上60日均線 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[2008, 51.5, 3.83, 4.16], [284, 48.2, -1.02, -0.59], None, None],
    "KDJ近3日內黃金交叉 ＋ 強勢突破盤 ＋ 短線過熱(高於月線≥20%)": [[1840, 52.4, 2.08, 3.15], [242, 50.0, -0.04, 0.78], [35, 60.0, 11.25, 0.44], [162, 43.8, 0.26, -0.66]],
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[5279, 51.8, 3.74, 6.82], [680, 46.9, -1.32, -0.04], [105, 63.8, 2.09, -0.62], [524, 45.6, -1.15, -3.84]],
    "OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[3021, 52.6, 3.17, 4.58], [402, 46.3, -1.1, 0.58], [57, 61.4, 4.83, 0.53], [243, 51.4, 1.15, 0.03]],
    "回後買上漲全通過 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[2086, 53.0, 3.85, 4.41], [234, 41.0, -2.43, -1.72], None, [161, 44.7, -0.71, -2.4]],
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS低於預期": [[548, 53.8, 5.43, 3.62], [80, 51.2, -1.03, 0.78], None, [51, 41.2, -5.07, -2.17]],
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[2729, 54.6, 5.09, 6.14], [350, 51.1, -0.39, 0.14], None, [195, 46.7, -0.5, -1.38]],
    "回後買上漲全通過 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[686, 52.6, 5.31, 3.07], [102, 43.1, -0.83, -0.27], None, [64, 28.1, -6.28, -3.52]],
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[3979, 52.4, 4.03, 6.37], [502, 48.0, -1.35, -0.65], [39, 69.2, 1.15, 0.04], [325, 45.8, -1.32, -2.32]],
    "短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10% ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[4610, 52.0, 3.63, 6.42], [586, 46.9, -1.84, -1.07], [67, 71.6, 4.6, -0.36], [398, 44.7, -1.71, -3.23]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期 ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[3012, 52.9, 3.8, 6.01], [390, 49.2, -1.82, -1.02], [47, 83.0, 9.62, 3.75], [266, 44.4, -1.25, -1.65]],
    "短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[5299, 51.7, 3.7, 6.82], [682, 46.8, -1.44, -0.07], [106, 64.2, 2.05, -0.64], [528, 45.3, -1.36, -3.92]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 母子懷抱(高檔)剛形成 ＋ 漲時量≥跌時量1.5倍(近20日)": [[240, 54.2, 4.59, 1.98], [39, 66.7, 9.38, 1.95], None, [30, 73.3, 8.72, 1.97]],
    "短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10% ＋ 量能區間高檔(≥90百分位)": [[5213, 51.9, 3.81, 6.92], [671, 47.1, -1.25, -0.05], [103, 64.1, 2.15, -0.66], [515, 45.8, -0.99, -3.79]],
    "短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口 ＋ 量能區間高檔(≥90百分位)": [[2699, 51.6, 2.97, 4.48], [292, 52.7, 1.46, 1.11], [66, 71.2, 8.87, 0.92], [270, 46.7, -0.58, -1.13]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[1886, 50.0, 2.71, 3.38], [232, 39.2, -4.49, -0.09], [33, 75.8, 8.97, 1.29], [164, 47.6, -1.14, -1.29]],
    "回後買上漲全通過 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[2480, 52.1, 3.27, 4.46], None, [41, 65.9, 8.6, 0.94], None],
    "均線多頭排列(5>20>60且站上月線) ＋ 近1季財報EPS低於預期 ＋ 近5日跌幅≥8%(短線超跌)": [[412, 46.4, 5.27, 2.28], [119, 43.7, -2.18, -0.95], None, [66, 57.6, 7.06, 1.24]],
    "均線多頭排列(5>20>60且站上月線) ＋ 近5日跌幅≥8%(短線超跌) ＋ 量能區間高檔(≥90百分位)": [[322, 52.2, 5.47, 2.35], [76, 48.7, -0.19, 0.38], None, [71, 52.1, 2.76, 1.42]],
    "KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[1702, 55.8, 5.15, 6.33], [193, 45.1, -4.15, -1.26], None, [120, 51.7, 1.19, 0.71]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[3995, 52.9, 3.95, 6.11], [500, 48.4, -0.59, -0.55], [57, 68.4, 4.08, -0.49], [313, 45.4, -1.43, -2.9]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": [[1133, 52.1, 3.54, 3.0], [150, 35.3, -5.33, -0.59], None, [95, 53.7, 2.08, 0.11]],
    "KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%)": [[2718, 54.5, 4.7, 6.51], [321, 44.9, -4.46, -1.43], [35, 54.3, 4.57, 0.57], [193, 51.3, 0.69, -0.57]],
    "KDJ近3日內死亡交叉 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[2715, 54.5, 4.71, 6.53], [321, 44.9, -4.46, -1.43], [35, 54.3, 4.57, 0.57], [190, 52.1, 1.27, -0.06]],
    "KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[2707, 54.6, 4.7, 6.54], [320, 45.0, -4.39, -1.41], [33, 54.5, 4.85, 0.51], [190, 52.1, 1.27, -0.06]],
    "KDJ近3日內死亡交叉 ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[2392, 54.4, 4.16, 5.79], [280, 43.9, -4.76, -0.8], [31, 54.8, 5.79, 0.64], [147, 50.3, -0.35, -0.43]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[4579, 52.8, 4.27, 6.94], [578, 48.4, -0.4, 0.09], [89, 60.7, 1.85, -0.54], [413, 47.0, -0.7, -3.63]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[1919, 49.3, 2.6, 4.49], [255, 36.5, -5.21, -0.32], [34, 76.5, 9.13, 1.2], [185, 49.2, -0.47, -1.29]],
    "均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[4345, 52.2, 4.0, 6.75], [562, 45.4, -1.7, 0.41], [57, 63.2, 0.98, -0.61], [367, 50.7, 1.0, -1.42]],
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[4692, 51.8, 2.95, 5.38], None, [88, 79.5, 6.01, 0.65], None],
    "回後買上漲全通過 ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[1041, 52.6, 4.2, 2.97], [139, 44.6, -3.45, -1.85], None, [92, 37.0, -4.28, -4.32]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": [[1999, 53.3, 3.91, 5.17], [198, 39.4, -3.08, -1.54], [30, 60.0, 9.54, 0.82], [149, 47.7, -0.51, -2.04]],
    "均線多頭排列(5>20>60且站上月線) ＋ 母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%)": [[132, 50.0, 5.51, 2.17], None, None, None],
    "多方力道≥65 ＋ 母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%)": [[134, 51.5, 6.48, 2.56], None, None, None],
    "大盤站上20日均線 ＋ 母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%)": [[141, 50.4, 5.39, 2.23], None, None, None],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 中期強勢(12-1月勝大盤≥20%) ＋ 夜星剛形成": [[184, 48.9, 1.06, 0.98], [34, 55.9, 2.15, 0.8], None, [37, 70.3, 6.76, 1.02]],
    "KDJ近3日內死亡交叉 ＋ 多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[2534, 54.9, 4.91, 6.61], [301, 45.8, -4.36, -1.35], None, [174, 53.4, 1.42, -0.24]],
    "大盤站上60日均線 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[3585, 52.4, 3.83, 6.04], [460, 45.0, -2.23, -0.58], None, None],
    "半年強勢(6-1月勝大盤≥10%) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[4894, 51.6, 3.08, 6.27], None, [89, 77.5, 9.05, 2.12], None],
    "KDJ近3日內死亡交叉 ＋ 多方力道≥80 ＋ 短線過熱(高於月線≥20%)": [[2095, 56.5, 5.48, 7.25], [258, 48.1, -3.28, -0.81], None, [147, 55.8, 1.93, 0.14]],
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[3401, 54.7, 5.64, 6.81], [420, 49.0, -0.14, 0.72], [37, 51.4, -4.63, -0.93], [295, 48.5, 0.87, -2.09]],
    "短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 量能區間高檔(≥90百分位)": [[3416, 51.5, 3.21, 5.3], [468, 47.2, -1.38, -0.61], [58, 69.0, 5.1, -0.18], [341, 42.5, -2.91, -3.82]],
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[4542, 52.5, 4.27, 6.89], [582, 47.3, -0.91, 0.21], [65, 56.9, -2.2, -0.66], [431, 46.4, -0.55, -2.77]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[8286, 55.0, 4.55, 9.92], None, [150, 66.7, 5.74, 2.49], None],
    "均線多頭排列(5>20>60且站上月線) ＋ 多方力道≥80 ＋ 近5日跌幅≥8%(短線超跌)": [[475, 53.5, 5.08, 3.08], [132, 62.9, 5.31, 1.69], None, [67, 55.2, 4.56, 0.79]],
    "回後買上漲全通過 ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[1443, 52.3, 3.91, 4.2], [198, 41.9, -3.2, -2.52], None, [143, 44.8, -0.76, -1.25]],
    "多方力道≥80 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[7245, 54.7, 4.19, 8.28], None, [59, 61.0, -1.68, -1.15], None],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[3419, 54.5, 4.52, 6.98], [335, 51.9, 0.31, -0.39], [66, 81.8, 5.6, 0.14], [236, 46.6, -0.04, -1.11]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期 ＋ 量能區間高檔(≥90百分位)": [[3280, 53.7, 4.23, 7.06], [429, 48.0, -1.47, -0.68], [73, 72.6, 6.11, 1.63], [335, 44.2, -0.5, -2.49]],
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[5054, 51.5, 3.22, 6.13], [648, 47.4, -1.56, 0.12], [101, 66.3, 3.23, -0.34], [487, 44.1, -2.12, -3.94]],
    "OBV能量潮創60日新高 ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": [[1607, 52.8, 3.26, 4.15], [190, 40.5, -2.09, -1.54], None, [125, 46.4, 0.35, -1.04]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 近5日跌幅≥8%(短線超跌)": [[759, 50.3, 2.2, 2.55], [208, 60.1, 2.04, 0.83], None, [168, 61.9, 7.26, 1.03]],
    "KDJ近3日內死亡交叉 ＋ KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": [[1028, 54.8, 4.31, 4.94], [142, 47.2, -3.5, -1.11], None, [67, 41.8, -2.91, -0.89]],
    "KDJ近3日內死亡交叉 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[2389, 56.0, 5.2, 6.38], [278, 44.6, -4.31, -1.54], None, [167, 53.3, 0.61, -0.63]],
    "KDJ近3日內死亡交叉 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[2718, 54.5, 4.7, 6.51], [321, 44.9, -4.46, -1.43], None, None],
    "KDJ近3日內死亡交叉 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": [[2416, 54.9, 4.92, 6.96], [306, 44.1, -4.7, -1.32], None, [156, 53.8, 2.25, 0.36]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": [[3601, 54.3, 4.25, 7.46], [355, 43.4, -2.53, 1.1], [58, 72.4, 7.36, 1.92], [291, 56.4, 4.35, 0.8]],
    "短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[3637, 51.4, 3.06, 5.01], [452, 49.3, -0.92, -0.83], [61, 73.8, 5.57, -0.17], [322, 41.6, -2.88, -3.14]],
    "均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[3682, 52.3, 3.6, 6.3], [481, 46.2, -2.22, -0.81], [32, 75.0, 4.84, 0.02], [247, 49.8, 0.07, -0.88]],
    "創52週新高 ＋ 爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%)": [[1019, 51.9, 4.16, 3.57], [128, 46.9, -1.13, -0.44], None, [88, 53.4, 0.31, -0.27]],
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[11169, 52.3, 3.2, 7.82], None, [221, 67.0, 4.58, 1.25], None],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%)": [[8286, 55.0, 4.55, 9.92], [766, 47.7, -1.3, -1.25], [150, 66.7, 5.74, 2.49], [552, 51.4, 1.11, -1.22]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 多方力道≥80 ＋ 短線過熱(高於月線≥20%)": [[5816, 56.8, 5.31, 10.04], [549, 51.4, -0.08, -0.72], [46, 60.9, -2.17, -0.8], [357, 54.9, 2.7, 0.16]],
    "大盤站上20日均線 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[11135, 52.4, 3.23, 7.84], None, [215, 67.0, 4.94, 1.4], None],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[8281, 55.0, 4.55, 9.92], [766, 47.7, -1.3, -1.25], [148, 66.9, 5.95, 2.6], [552, 51.4, 1.11, -1.22]],
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[11135, 52.4, 3.23, 7.84], [1204, 45.8, -2.41, -1.51], [215, 67.0, 4.94, 1.4], [834, 47.5, -0.59, -3.57]],
    "均線多頭排列(5>20>60且站上月線) ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[9174, 52.8, 3.54, 8.42], None, [92, 69.6, 3.86, 0.43], None],
    "布林通道收窄(寬度近半年最低20%) ＋ 近1季財報EPS低於預期 ＋ 近5日跌幅≥8%(短線超跌)": [[720, 48.1, 0.53, -0.99], [234, 39.3, -1.59, -0.09], None, [283, 63.3, 5.56, 1.89]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%)": [[113, 50.4, 6.12, 2.2], None, None, None],
    "KDJ近3日內黃金交叉 ＋ 回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": [[1125, 52.3, 3.37, 2.97], [163, 41.7, -3.21, -0.98], None, [98, 43.9, -2.01, -1.06]],
    "爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS大幅優於預期(≥10%)": [[1821, 53.7, 4.63, 5.19], [240, 46.7, -2.64, -1.73], [40, 82.5, 12.33, 3.7], [157, 45.2, -0.42, -0.56]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS低於預期 ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[1233, 53.2, 5.27, 5.3], [142, 46.5, -2.12, -0.66], None, [101, 46.5, -3.33, -2.6]],
    "大盤站上60日均線 ＋ 短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位)": [[5299, 51.7, 3.7, 6.82], [682, 46.8, -1.44, -0.07], None, None],
    "多方力道≥65 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[9753, 52.9, 3.56, 8.04], None, [121, 64.5, 1.38, 0.47], None],
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[11003, 52.5, 3.3, 7.97], None, [210, 67.6, 5.23, 1.52], None],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[8242, 55.1, 4.61, 10.02], [764, 47.6, -1.29, -1.23], [147, 67.3, 6.09, 2.64], [550, 51.5, 1.14, -1.09]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[7436, 55.6, 4.83, 9.77], [674, 48.4, -0.39, -0.94], [119, 68.1, 5.17, 1.46], [458, 53.1, 1.66, -0.12]],
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[4236, 52.2, 2.84, 4.98], None, [101, 72.3, 6.91, 1.01], None],
    "均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[3143, 52.5, 3.22, 5.41], [288, 50.7, -0.02, 0.99], [40, 70.0, 7.26, 0.32], [205, 48.8, -0.03, 0.29]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[3071, 54.8, 4.36, 6.87], [204, 53.4, 1.18, 0.14], [65, 69.2, 4.4, 0.57], [212, 47.6, -1.04, -1.83]],
    "短線過熱(高於月線≥20%)": [[11169, 52.3, 3.2, 7.82], [1206, 45.7, -2.47, -1.55], [221, 67.0, 4.58, 1.25], [839, 47.2, -0.74, -3.64]],
    "大盤站上20日均線 ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[10533, 52.2, 2.89, 7.0], None, [213, 68.1, 5.32, 1.64], None],
    "KDJ近3日內黃金交叉 ＋ 創52週新高 ＋ 短線過熱(高於月線≥20%)": [[1382, 55.9, 4.35, 4.49], [177, 45.8, -1.88, -0.14], None, [107, 52.3, 0.59, 0.13]],
    "大盤站上20日均線 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[11169, 52.3, 3.2, 7.82], None, None, None],
    "大盤站上20日均線 ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[7158, 53.3, 3.25, 6.54], None, [149, 76.5, 9.76, 4.86], None],
    "短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[11003, 52.5, 3.3, 7.97], [1190, 46.1, -2.31, -1.44], [210, 67.6, 5.23, 1.52], [825, 47.6, -0.49, -3.52]],
    "母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[139, 51.1, 5.78, 2.37], None, None, None],
    "母子懷抱(高檔)剛形成 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[140, 50.7, 5.49, 2.25], None, None, None],
    "母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%)": [[141, 50.4, 5.39, 2.23], None, None, None],
    "半年強勢(6-1月勝大盤≥10%) ＋ 近20日強於大盤≥10% ＋ 近5日跌幅≥8%(短線超跌)": [[1053, 45.6, 0.82, 1.62], [330, 54.8, 1.04, 0.09], None, [425, 62.1, 4.64, 1.64]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS低於預期 ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[1287, 53.3, 5.06, 5.18], [167, 44.3, -1.61, 0.18], None, [100, 45.0, -2.89, -1.83]],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[1579, 53.3, 2.56, 2.31], [168, 60.7, 4.31, 2.25], None, [140, 40.7, -2.57, -2.7]],
    "多方力道≥80 ＋ 大盤站上60日均線 ＋ 近5日跌幅≥8%(短線超跌)": [[588, 54.9, 4.68, 3.25], [161, 63.4, 4.29, 1.45], None, None],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS低於預期": [[846, 52.6, 3.72, 3.21], [99, 45.5, -2.71, -0.4], None, [63, 52.4, 3.66, 0.39]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[4815, 51.9, 3.22, 6.53], [580, 40.9, -4.19, 0.11], [87, 78.2, 9.42, 2.24], [400, 54.5, 3.15, -0.94]],
    "OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[2419, 51.6, 2.77, 3.27], [309, 49.2, -0.2, 0.94], [33, 75.8, 10.17, 2.22], [182, 47.3, 0.4, -0.38]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[4069, 53.4, 3.78, 6.22], [488, 42.4, -3.25, -0.03], [61, 73.8, 8.14, 1.18], [332, 53.6, 2.92, -0.84]],
    "回後買上漲全通過 ＋ 短線過熱(高於月線≥20%)": [[2480, 52.1, 3.27, 4.46], [287, 39.0, -3.96, -2.45], [41, 65.9, 8.6, 0.94], [195, 43.1, -1.56, -3.08]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[7515, 55.2, 4.74, 9.95], [701, 48.1, -1.09, -1.2], [79, 63.3, 1.93, -0.14], [475, 52.2, 1.47, -0.96]],
    "回後買上漲全通過 ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[2472, 52.1, 3.29, 4.51], [285, 38.6, -4.26, -2.96], [41, 65.9, 8.6, 0.94], [193, 43.0, -1.62, -3.07]],
    "回後買上漲全通過 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[2473, 52.1, 3.28, 4.43], [287, 39.0, -3.96, -2.45], [39, 66.7, 9.5, 1.3], [193, 43.5, -1.33, -2.87]],
    "大盤站上20日均線 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[9512, 53.6, 3.73, 8.07], None, [154, 64.3, 4.39, 0.81], None],
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[3379, 52.9, 3.33, 5.26], [288, 52.4, 1.47, 1.25], [44, 68.2, 6.0, 1.24], [260, 46.5, -1.03, -1.0]],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%) ＋ 距52週高點≤5%": [[1538, 55.5, 4.02, 4.44], [181, 48.6, -1.79, -0.61], None, [121, 50.4, 1.34, -0.27]],
    "短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[4692, 51.8, 2.95, 5.38], [550, 48.7, -1.25, -0.3], [88, 79.5, 6.01, 0.65], [387, 42.4, -2.29, -3.31]],
    "均線多頭排列(5>20>60且站上月線) ＋ 多方力道≥80 ＋ 短線過熱(高於月線≥20%)": [[6868, 54.5, 4.16, 8.96], [746, 49.6, -1.15, -0.45], [49, 63.3, -1.0, 0.43], [426, 52.3, 2.15, -0.96]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[7867, 54.6, 4.12, 8.75], [707, 47.0, -1.48, -1.84], [146, 66.4, 5.74, 2.4], [507, 50.9, 0.44, -1.64]],
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[4677, 51.8, 2.99, 5.43], [550, 48.7, -1.25, -0.3], [87, 79.3, 6.07, 0.67], [384, 42.7, -2.02, -3.26]],
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[4218, 52.3, 2.89, 5.03], [370, 51.1, 0.18, 1.12], [98, 71.4, 7.14, 1.06], [329, 46.2, -1.0, -1.33]],
    "短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10% ＋ 近3日向上跳空缺口": [[4153, 52.6, 3.04, 5.08], [365, 51.0, 0.21, 1.15], [94, 72.3, 7.6, 1.04], [322, 46.3, -0.97, -1.31]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[6124, 54.9, 3.99, 6.89], [622, 48.6, -1.07, -1.03], [107, 72.0, 9.3, 3.36], [425, 49.6, 0.49, -1.33]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[5450, 56.0, 4.54, 8.14], [495, 50.1, -0.43, 0.9], [104, 74.0, 10.27, 3.47], [344, 50.9, 0.9, -0.7]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": [[7096, 55.2, 4.67, 9.76], [679, 47.3, -1.4, -0.82], [68, 69.1, 4.49, 0.4], [419, 55.1, 2.94, 1.46]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": [[4150, 54.2, 4.07, 6.87], [397, 47.6, -0.5, -0.32], [73, 65.8, 10.9, 2.18], [248, 56.0, 3.36, 1.58]],
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[10533, 52.2, 2.89, 7.0], [1118, 45.3, -2.7, -1.56], [213, 68.1, 5.32, 1.64], [757, 46.0, -1.52, -4.07]],
    "短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[4236, 52.2, 2.84, 4.98], [370, 51.1, 0.18, 1.12], [101, 72.3, 6.91, 1.01], [331, 45.9, -1.11, -1.37]],
    "均線多頭排列(5>20>60且站上月線) ＋ 多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[8579, 53.1, 3.71, 8.54], [949, 45.7, -2.32, -1.17], [73, 67.1, 1.62, 0.67], [541, 51.8, 1.5, -1.37]],
    "多方力道≥80 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[6691, 55.2, 4.4, 8.09], [711, 49.9, -0.69, -0.76], [49, 55.1, -2.91, -1.44], [422, 51.7, 1.57, -1.7]],
    "布林通道高檔(≥80%) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[10504, 52.2, 2.92, 7.02], [1117, 45.4, -2.66, -1.54], [207, 68.1, 5.72, 1.82], [753, 46.2, -1.4, -3.98]],
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[4212, 52.1, 2.8, 5.04], [368, 50.8, 0.18, 1.09], [101, 72.3, 6.91, 1.01], [327, 45.3, -1.32, -1.44]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期 ＋ 近20日強於大盤≥10%": [[7078, 53.6, 3.34, 6.65], [744, 48.1, -2.02, -0.74], [143, 76.2, 10.19, 5.0], [517, 47.0, -0.57, -2.85]],
    "均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": [[9174, 52.8, 3.54, 8.42], [1028, 45.4, -2.53, -1.1], [92, 69.6, 3.86, 0.43], [601, 51.6, 1.36, -1.66]],
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[10381, 52.4, 2.99, 7.16], [1103, 45.7, -2.56, -1.46], [202, 68.8, 6.04, 1.96], [745, 46.4, -1.3, -3.91]],
    "均線多頭排列(5>20>60且站上月線) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[9168, 52.9, 3.56, 8.45], [1028, 45.4, -2.53, -1.1], [92, 69.6, 3.86, 0.43], [601, 51.6, 1.36, -1.66]],
    "回後買上漲全通過 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[2480, 52.1, 3.27, 4.46], [287, 39.0, -3.96, -2.45], None, None],
    "均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[5972, 54.3, 3.86, 7.02], [659, 47.3, -2.14, -0.71], [59, 72.9, 7.23, 1.3], [403, 48.9, 0.18, -1.32]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 夜星剛形成 ＋ 近1季財報EPS大幅優於預期(≥10%)": [[245, 44.5, 0.66, 0.78], [55, 58.2, 4.47, 0.77], None, [58, 69.0, 10.24, 1.58]],
    "爆量(≥2倍均量) ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[1465, 51.7, 3.2, 3.59], [175, 53.1, 1.14, -0.01], [30, 76.7, 15.85, 1.89], [142, 43.7, -2.17, -2.23]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": [[4894, 51.6, 3.08, 6.27], [589, 40.4, -4.32, 0.1], [89, 77.5, 9.05, 2.12], [406, 53.9, 2.67, -1.14]],
    "KDJ近3日內死亡交叉 ＋ 創52週新高 ＋ 短線過熱(高於月線≥20%)": [[725, 58.2, 5.99, 5.99], [96, 42.7, -5.39, -1.27], None, [46, 54.3, 3.0, 1.27]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[4885, 51.6, 3.13, 6.36], [589, 40.4, -4.32, 0.1], [88, 78.4, 9.47, 2.22], [402, 54.5, 3.0, -1.06]],
    "大盤站上60日均線 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[4681, 51.9, 3.52, 6.35], [591, 46.7, -1.92, -1.09], None, None],
    "MACD近3日內黃金交叉 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[1021, 45.9, 0.32, 0.52], None, None, None],
    "回後買上漲全通過 ＋ 多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[2087, 52.2, 3.41, 4.76], [245, 38.8, -3.5, -1.82], None, [154, 44.2, -0.83, -2.35]],
    "多方力道≥80 ＋ 近20日強於大盤≥10% ＋ 近5日跌幅≥8%(短線超跌)": [[519, 55.7, 5.22, 3.21], [151, 61.6, 4.03, 1.3], None, [90, 52.2, 2.73, 0.24]],
    "回後買上漲全通過 ＋ 多方力道≥80 ＋ 短線過熱(高於月線≥20%)": [[1475, 53.9, 3.89, 4.18], [163, 41.1, -3.25, -0.89], None, [109, 46.8, -0.52, -1.83]],
    "短線過熱(高於月線≥20%) ＋ 量能區間高檔(≥90百分位) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[3069, 51.2, 2.99, 4.26], [407, 50.1, -0.91, 0.46], [57, 75.4, 6.83, 0.96], [300, 40.3, -3.54, -3.28]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[8286, 55.0, 4.55, 9.92], [766, 47.7, -1.3, -1.25], None, None],
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[9753, 52.9, 3.56, 8.04], [1073, 45.9, -2.29, -1.48], [121, 64.5, 1.38, 0.47], [692, 48.6, -0.21, -2.89]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[9512, 53.6, 3.73, 8.07], [1020, 46.9, -1.47, -1.1], [154, 64.3, 4.39, 0.81], [663, 48.9, -0.32, -3.44]],
    "MACD近3日內黃金交叉 ＋ 多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[699, 47.5, 0.78, 0.53], [101, 55.4, 2.74, 1.43], None, [76, 46.1, -0.82, 0.3]],
    "多方力道≥65 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[9744, 52.9, 3.57, 8.05], [1073, 45.9, -2.29, -1.48], [119, 64.7, 1.63, 0.5], [691, 48.6, -0.19, -2.88]],
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[9689, 52.9, 3.59, 8.11], [1066, 46.2, -2.21, -1.41], [117, 65.0, 1.77, 0.49], [686, 48.7, -0.18, -2.9]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[9508, 53.6, 3.75, 8.1], [1020, 46.9, -1.47, -1.1], [154, 64.3, 4.39, 0.81], [660, 49.1, -0.18, -3.29]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[9478, 53.7, 3.79, 8.17], [1020, 46.9, -1.47, -1.1], [153, 64.7, 4.52, 0.9], [659, 49.2, -0.1, -3.23]],
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%)": [[7245, 54.7, 4.19, 8.28], [791, 49.7, -1.26, -0.9], [59, 61.0, -1.68, -1.15], [488, 50.4, 1.2, -2.31]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[7158, 53.3, 3.25, 6.54], [748, 47.9, -2.12, -0.83], [149, 76.5, 9.76, 4.86], [525, 46.7, -0.67, -2.9]],
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[6286, 54.1, 3.66, 6.98], [671, 47.5, -2.13, -0.85], [82, 69.5, 5.76, 1.65], [440, 47.7, -0.04, -2.04]],
    "多方力道≥80 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[7245, 54.7, 4.19, 8.28], [791, 49.7, -1.26, -0.9], [59, 61.0, -1.68, -1.15], [487, 50.5, 1.22, -2.3]],
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[7237, 54.7, 4.2, 8.29], [791, 49.7, -1.26, -0.9], [59, 61.0, -1.68, -1.15], [485, 50.7, 1.23, -2.29]],
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[7146, 53.4, 3.26, 6.54], [748, 47.9, -2.12, -0.83], [146, 76.0, 9.99, 4.92], [523, 46.8, -0.6, -2.86]],
    "均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[9122, 52.9, 3.59, 8.5], [1026, 45.3, -2.56, -1.11], [92, 69.6, 3.86, 0.43], [601, 51.6, 1.36, -1.66]],
    "均線多頭排列(5>20>60且站上月線) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[8125, 53.8, 3.94, 8.62], [888, 46.3, -1.68, -0.83], [73, 65.8, 3.81, -0.16], [513, 51.3, 1.07, -1.68]],
    "OBV能量潮創60日新高 ＋ 多方力道≥80 ＋ 短線過熱(高於月線≥20%)": [[3566, 54.2, 3.72, 6.23], [377, 47.5, -1.62, -0.58], [30, 50.0, -4.37, -1.15], [201, 53.2, 2.61, 1.33]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 夜星剛形成 ＋ 近1季財報EPS低於預期": [[130, 44.6, 1.02, 0.68], None, None, [32, 81.2, 12.18, 3.59]],
    "布林通道高檔(≥80%) ＋ 母子懷抱(高檔)剛形成 ＋ 短線過熱(高於月線≥20%)": [[121, 52.9, 7.26, 2.67], None, None, None],
    "半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[1746, 51.1, 3.87, 4.73], [151, 43.7, -1.34, 0.85], [52, 75.0, 9.93, 1.67], [135, 51.1, 2.64, 0.23]],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[2045, 53.6, 3.42, 4.23], [263, 51.7, 0.52, 0.89], None, [168, 45.2, -2.32, -2.84]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ MACD近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%)": [[622, 50.5, 2.11, 1.93], [89, 51.7, 1.58, 1.15], None, [54, 57.4, 3.65, 1.01]],
    "半年強勢(6-1月勝大盤≥10%) ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[4603, 51.2, 2.8, 5.73], [537, 39.3, -4.77, 0.07], [86, 77.9, 9.48, 2.12], [357, 53.2, 1.5, -1.24]],
    "KDJ近3日內黃金交叉 ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[1245, 53.2, 2.93, 3.31], [195, 56.4, 1.74, 1.07], None, [113, 39.8, -3.93, -2.38]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期 ＋ 近3日向上跳空缺口": [[2841, 53.5, 3.22, 4.28], [247, 50.2, -0.81, -0.98], [67, 82.1, 10.84, 2.95], [219, 45.7, -2.52, -2.53]],
    "多方力道≥65 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[8600, 53.7, 3.92, 8.09], [929, 46.7, -1.51, -1.01], [91, 59.3, 1.61, -0.57], [568, 50.2, 0.51, -2.55]],
    "OBV能量潮創60日新高 ＋ 大盤站上20日均線 ＋ 短線過熱(高於月線≥20%)": [[5258, 52.6, 3.19, 5.52], None, [93, 66.7, 11.39, 2.39], None],
    "回後買上漲全通過 ＋ 短線過熱(高於月線≥20%) ＋ 近3日向上跳空缺口": [[1092, 52.8, 3.16, 2.92], [100, 45.0, -0.52, -0.57], None, [89, 40.4, -3.08, -2.39]],
    "CMF資金流買方佔優(近20日≥0.1) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS低於預期": [[2188, 54.1, 4.68, 5.48], [212, 44.3, -2.98, -1.71], [39, 43.6, -7.78, -2.16], [132, 56.1, 2.13, 0.03]],
    "大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[11169, 52.3, 3.2, 7.82], [1206, 45.7, -2.47, -1.55], None, None],
    "多方力道≥65 ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[3922, 52.3, 3.29, 5.16], [456, 49.8, -0.71, 0.03], [47, 83.0, 4.95, 1.12], [310, 43.9, -1.75, -2.65]],
    "多方力道≥65 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[9753, 52.9, 3.56, 8.04], [1073, 45.9, -2.29, -1.48], None, None],
    "多方力道≥80 ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[2650, 54.3, 4.21, 4.85], [308, 52.3, 0.05, 0.37], None, [184, 44.6, -0.49, -1.89]],
    "多方力道≥80 ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[7245, 54.7, 4.19, 8.28], [791, 49.7, -1.26, -0.9], None, None],
    "大盤站上60日均線 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[11135, 52.4, 3.23, 7.84], [1204, 45.8, -2.41, -1.51], None, None],
    "多方力道≥65 ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[9135, 52.7, 3.21, 7.21], [988, 45.5, -2.57, -1.48], [114, 66.7, 2.59, 0.48], [615, 47.3, -1.14, -3.47]],
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[6806, 53.2, 3.1, 5.96], [704, 47.9, -2.22, -1.22], [145, 76.6, 9.87, 4.86], [490, 45.7, -1.8, -3.77]],
    "OBV能量潮創60日新高 ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[5211, 52.7, 3.21, 5.46], [597, 45.1, -2.11, -0.53], [93, 66.7, 11.39, 2.39], [338, 52.4, 1.85, 0.18]],
    "KDJ近3日內死亡交叉 ＋ 短線過熱(高於月線≥20%) ＋ 距52週高點≤5%": [[910, 59.7, 5.09, 5.51], [104, 44.2, -3.22, -1.63], None, [56, 57.1, 2.47, 1.02]],
    "相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS低於預期": [[3109, 51.8, 3.87, 5.22], [345, 42.9, -3.8, -2.74], [54, 44.4, -6.34, -2.09], [204, 52.5, 0.03, -1.65]],
    "大盤站上60日均線 ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[11003, 52.5, 3.3, 7.97], [1190, 46.1, -2.31, -1.44], None, None],
    "均線多頭排列(5>20>60且站上月線) ＋ 大盤站上60日均線 ＋ 短線過熱(高於月線≥20%)": [[9174, 52.8, 3.54, 8.42], [1028, 45.4, -2.53, -1.1], None, None],
    "半年強勢(6-1月勝大盤≥10%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 近5日跌幅≥8%(短線超跌)": [[1128, 47.1, 0.21, 0.95], [326, 60.1, 3.72, 1.54], None, [353, 64.0, 4.26, 1.86]],
    "OBV能量潮創60日新高 ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[4977, 52.8, 3.27, 5.6], [573, 45.5, -1.9, -0.67], [83, 65.1, 10.07, 1.88], [321, 52.0, 2.01, 0.15]],
    "OBV能量潮創60日新高 ＋ 多方力道≥65 ＋ 短線過熱(高於月線≥20%)": [[4691, 52.3, 3.22, 5.58], [536, 45.1, -1.71, -0.39], [58, 60.3, 5.04, 0.72], [282, 53.5, 3.05, 1.08]],
    "大盤站上60日均線 ＋ 短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期": [[7158, 53.3, 3.25, 6.54], [748, 47.9, -2.12, -0.83], None, None],
    "多方力道≥80 ＋ 大盤站上20日均線 ＋ 近5日跌幅≥8%(短線超跌)": [[588, 54.9, 4.68, 3.25], None, None, None],
    "均線多頭排列(5>20>60且站上月線) ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[8566, 52.7, 3.19, 7.51], [942, 45.0, -2.8, -1.11], [90, 70.0, 3.91, 0.41], [529, 50.9, 0.45, -1.62]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS優於預期 ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[3069, 52.7, 2.84, 4.97], [372, 50.8, -1.25, -1.49], [60, 90.0, 10.11, 4.43], [249, 41.0, -2.28, -1.95]],
    "大盤跌破60日均線 ＋ 母子懷抱(低檔)剛形成 ＋ 近3日向上跳空缺口": [None, None, None, [144, 70.1, 6.85, 1.15]],
    "回後買上漲全通過 ＋ 短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10%": [[2446, 52.3, 3.35, 4.48], [283, 38.9, -3.95, -2.43], [38, 65.8, 9.37, 1.36], [191, 44.0, -1.29, -2.84]],
    "MACD近3日內黃金交叉 ＋ 爆量(≥1.5倍均量) ＋ 短線過熱(高於月線≥20%)": [[665, 47.4, 0.88, 0.25], [115, 52.2, 0.25, 0.92], None, [77, 50.6, -0.63, 0.26]],
    "布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[4650, 51.8, 2.98, 5.39], [542, 49.3, -1.04, -0.2], [88, 79.5, 6.01, 0.65], [382, 42.9, -2.02, -3.01]],
    "OBV能量潮創60日新高 ＋ 相對強弱為正(強於大盤) ＋ 短線過熱(高於月線≥20%)": [[5248, 52.6, 3.19, 5.54], [604, 45.2, -2.08, -0.47], [92, 66.3, 11.55, 2.43], [340, 52.9, 2.22, 0.47]],
    "短線過熱(高於月線≥20%) ＋ 近20日強於大盤≥10% ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[4610, 52.0, 3.09, 5.51], [541, 49.0, -1.16, -0.28], [84, 79.8, 6.29, 0.82], [378, 42.9, -1.88, -3.23]],
    "漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%) ＋ 量能斜率轉強(近5日均量>近10日均量20%以上)": [[3969, 52.8, 3.46, 5.49], [456, 51.1, 0.34, 0.06], [71, 77.5, 5.89, 0.38], [295, 43.1, -1.91, -3.18]],
    "短線過熱(高於月線≥20%) ＋ 近1季財報EPS低於預期": [[3122, 51.8, 3.88, 5.23], [345, 42.9, -3.8, -2.74], [56, 42.9, -6.92, -2.1], [204, 52.5, 0.03, -1.65]],
    "OBV能量潮創60日新高 ＋ 短線過熱(高於月線≥20%)": [[5258, 52.6, 3.19, 5.52], [604, 45.2, -2.08, -0.47], [93, 66.7, 11.39, 2.39], [342, 52.6, 1.96, 0.1]],
    "強勢突破盤 ＋ 短線過熱(高於月線≥20%) ＋ 連續放量(近3日均量≥1.5倍前20日均量)": [[3509, 51.7, 2.92, 5.23], [425, 49.2, -0.86, -0.08], [55, 74.5, 2.39, 0.09], [299, 47.5, -0.32, -1.25]],
    "布林通道高檔(≥80%) ＋ 漲時量≥跌時量1.5倍(近20日) ＋ 短線過熱(高於月線≥20%)": [[8942, 53.5, 3.44, 7.37], [947, 46.3, -1.9, -1.25], [147, 66.0, 5.51, 1.4], [594, 47.3, -1.21, -3.79]],
    "大盤站上60日均線 ＋ 布林通道高檔(≥80%) ＋ 短線過熱(高於月線≥20%)": [[10533, 52.2, 2.89, 7.0], [1118, 45.3, -2.7, -1.56], None, None],
    "回後買上漲全通過 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": [[1987, 52.1, 3.15, 3.99], [241, 37.3, -4.21, -1.86], None, [141, 48.2, -0.28, -1.46]],
    "OBV能量潮創60日新高 ＋ 半年強勢(6-1月勝大盤≥10%) ＋ 短線過熱(高於月線≥20%)": [[2405, 51.9, 3.15, 3.07], [288, 40.3, -4.19, 0.77], [45, 77.8, 17.06, 2.63], [178, 59.0, 5.29, 1.69]],
    "OBV能量潮創60日新高 ＋ 均線多頭排列(5>20>60且站上月線) ＋ 短線過熱(高於月線≥20%)": [[4634, 52.4, 3.32, 5.8], [529, 44.2, -2.38, -0.32], [50, 60.0, 2.12, -0.02], [276, 55.1, 3.16, 1.36]],
    "中期強勢(12-1月勝大盤≥20%) ＋ 目標價上檔空間≥40%": [[2953, 46.2, 0.15, 2.09], [1099, 52.4, 2.45, 3.76], [100, 71.0, 2.32, 2.91], [1260, 62.7, 3.39, 5.63]],
    "毛利率年增≥2pp(最新季) ＋ 近1季財報EPS大幅優於預期(≥10%) ＋ 高Beta(>1.5)": [[10032, 52.4, 1.28, 5.99], [1790, 54.7, 1.38, 2.52], [254, 65.4, 6.23, 4.6], [2077, 59.6, 4.07, 6.75]],
}


def _cached_index_lists(token):
    import streamlit as _st

    @_st.cache_data(ttl=43200, show_spinner='📋 更新 S&P500／Nasdaq-100 成分股名單…')
    def _f(tok):
        return fetch_index_lists(tok)
    return _f(token)


def CONSTANTS():
    return dict(SP500_LIST=SP500_LIST, SP500_NAMES=SP500_NAMES, NASDAQ100_LIST=NASDAQ100_LIST, SOX_LIST=SOX_LIST,
                MY_LIST_DEFAULT=MY_LIST_DEFAULT, PINNED_COMBOS=PINNED_COMBOS, PINNED_COMBO_WINRATES=PINNED_COMBO_WINRATES,
                MOONSHOT_COMBOS=MOONSHOT_COMBOS, MOONSHOT_COMBO_STATS=MOONSHOT_COMBO_STATS,
                STOCK_PICK_COMBOS=STOCK_PICK_COMBOS, STOCK_PICK_STATS=STOCK_PICK_STATS, COMBO_REF_STATS=COMBO_REF_STATS,
                BT_WIN_COMBOS=BT_WIN_COMBOS, BT_WIN_STATS=BT_WIN_STATS, BT_HOT_COMBOS=BT_HOT_COMBOS, BT_HOT_STATS=BT_HOT_STATS,
                REGIME_STATS=REGIME_STATS)


if __name__ == '__main__':
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == 'daily':
        sys.exit(run_daily(sys.argv[2:]))
    main()
