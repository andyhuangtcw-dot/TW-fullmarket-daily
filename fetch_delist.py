# 一次性：2013 年後下市櫃的股票清單＋下市前的每日股價（評估回測的存活者偏差）
import os, time, requests, pandas as pd
tok = os.environ['FINMIND_TOKEN']; os.makedirs('data/delist', exist_ok=True)
S = requests.Session(); gap = 3600 / 4800; last = [0]
def get(ds, **kw):
    for k in range(80):
        w = last[0] + gap - time.time()
        if w > 0: time.sleep(w)
        last[0] = time.time()
        try:
            r = S.get('https://api.finmindtrade.com/api/v4/data', params=dict(dataset=ds, token=tok, **kw), timeout=120)
            if r.status_code == 200: return pd.DataFrame(r.json().get('data', []))
            print(ds, kw.get('data_id'), r.status_code, r.text[:200], flush=True); time.sleep(60 if r.status_code == 402 else 5)
        except Exception as e:
            print(ds, 'err', e, flush=True); time.sleep(5)
    return pd.DataFrame()
L = get('TaiwanStockDelisting')
print('下市清單', len(L), L.columns.tolist(), flush=True)
L.to_csv('data/delist/delisting.csv', index=False)
L['date'] = pd.to_datetime(L['date'], errors='coerce')
L = L[(L.date >= '2013-09-01') & L.stock_id.astype(str).str.fullmatch(r'\d{4}')]
print('2013-09 後下市的普通股', len(L), flush=True)
P, miss = [], []
for i, (sid, d) in enumerate(zip(L.stock_id.astype(str), L.date)):
    p = get('TaiwanStockPrice', data_id=sid, start_date='2012-08-01', end_date=str(d.date()))
    if len(p): P.append(p[['date', 'stock_id', 'open', 'max', 'min', 'close', 'Trading_Volume', 'Trading_money']])
    else: miss.append(sid)
    if i % 50 == 0: print(i, len(L), flush=True)
if P: pd.concat(P, ignore_index=True).to_parquet('data/delist/px_delist.parquet', compression='zstd', index=False)
open('data/delist/missing.txt', 'w').write('\n'.join(miss)); open('data/delist/DONE', 'w').write('1')
print('完成，股價', sum(len(x) for x in P), '筆，缺', len(miss), '檔', flush=True)
