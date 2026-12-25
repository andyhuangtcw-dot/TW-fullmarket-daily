# 一次性：歷史處置股／暫停交易紀錄（2013-09 起）。先試 FinMind 幾個可能的資料集名稱，逐年抓；抓不到就記下錯誤訊息
import os, time, requests, pandas as pd
tok = os.environ['FINMIND_TOKEN']; os.makedirs('data/disp', exist_ok=True)
S = requests.Session()
def get(ds, a, b):
    r = S.get('https://api.finmindtrade.com/api/v4/data', params=dict(dataset=ds, start_date=a, end_date=b, token=tok), timeout=120)
    j = r.json(); return r.status_code, j.get('msg'), pd.DataFrame(j.get('data', []))
for ds in ['TaiwanStockDispositionSecuritiesPeriod', 'TaiwanStockSuspended', 'TaiwanStockAttentionSecurities', 'TaiwanStockFullDeliveryStock']:
    L = []
    for y in range(2013, 2027):
        try:
            code, msg, d = get(ds, f'{y}-01-01', f'{y}-12-31')
        except Exception as e:
            print(ds, y, 'err', e, flush=True); continue
        print(ds, y, code, msg, len(d), (d.columns.tolist() if y == 2013 or len(L) == 0 else ''), flush=True)
        if code != 200: break
        if len(d): L.append(d)
        time.sleep(1)
    if L:
        D = pd.concat(L, ignore_index=True); D.to_csv(f'data/disp/{ds}.csv.gz', index=False)
        print(ds, '共', len(D), '筆', D.head(3).to_dict('records'), flush=True)
open('data/disp/DONE', 'w').write('1')
