# 一次性：全部上市櫃股票 2013-08 起的每日 OHLCV（未還原），補回測資料中斷的日子；依股票代號分 4 個 parquet 檔
import os, time, requests, pandas as pd
tok = os.environ['FINMIND_TOKEN']; ids = open('px_ids.txt').read().split()
os.makedirs('data/px', exist_ok=True)
S = requests.Session(); gap = 3600 / 4800; last = 0; t0 = time.time(); L, miss = [], []
def blocked():
    n = pd.Timestamp.utcnow(); return n.weekday() < 5 and (n.hour > 17 or (n.hour == 17 and n.minute >= 30))
for i, sid in enumerate(ids):
    while blocked(): time.sleep(60)
    for k in range(80):
        w = last + gap - time.time()
        if w > 0: time.sleep(w)
        last = time.time()
        try:
            r = S.get('https://api.finmindtrade.com/api/v4/data', params=dict(dataset='TaiwanStockPrice', data_id=sid, start_date='2013-08-01', end_date='2026-12-31', token=tok), timeout=120)
            if r.status_code == 200:
                d = pd.DataFrame(r.json().get('data', []))
                if len(d): L.append(d[['date', 'stock_id', 'open', 'max', 'min', 'close', 'Trading_Volume', 'Trading_money']])
                else: miss.append(sid)
                break
            print(sid, r.status_code, flush=True); time.sleep(60 if r.status_code == 402 else 5)
        except Exception as e:
            print(sid, 'err', e, flush=True); time.sleep(5)
    else:
        miss.append(sid)
    if i % 200 == 0: print(i, len(ids), f'{time.time() - t0:.0f}s', flush=True)
D = pd.concat(L, ignore_index=True); D['date'] = pd.to_datetime(D.date)
for c in ['open', 'max', 'min', 'close']: D[c] = D[c].astype('float32')
D['Trading_Volume'] = D.Trading_Volume.astype('int64'); D['Trading_money'] = D.Trading_money.astype('int64')
D = D.sort_values(['stock_id', 'date'])
for j, (a, b) in enumerate([('0', '2'), ('2', '4'), ('4', '6'), ('6', 'A')]):
    D[(D.stock_id >= a) & (D.stock_id < b)].to_parquet(f'data/px/px_{j}.parquet', compression='zstd', index=False)
open('data/px/missing.txt', 'w').write('\n'.join(miss)); open('data/px/DONE', 'w').write('1')
print('完成', len(D), '筆，缺', len(miss), '檔', f'{time.time() - t0:.0f}s', flush=True)
