# 一次性：0050／0056／006208 日價格＋配息、加權指數（TAIEX）、加權報酬指數，2007-01 起（B方案閒置資金停泊 0050、200日線濾網回測用）
import os, time, requests, pandas as pd
tok = os.environ['FINMIND_TOKEN']; OUT = 'data/etf'; os.makedirs(OUT, exist_ok=True)
S = requests.Session()
def get(ds, did, a, b):
    r = S.get('https://api.finmindtrade.com/api/v4/data', params=dict(dataset=ds, data_id=did, start_date=a, end_date=b, token=tok), timeout=120)
    j = r.json(); return r.status_code, j.get('msg'), pd.DataFrame(j.get('data', []))
JOBS = [('TaiwanStockPrice', x) for x in ('0050', '0056', '006208', 'TAIEX', 'TPEx')] + \
       [('TaiwanStockDividend', x) for x in ('0050', '0056', '006208')] + \
       [('TaiwanStockTotalReturnIndex', x) for x in ('TAIEX', 'TPEx')]
for ds, did in JOBS:
    L = []
    for y0 in range(2007, 2027, 5):   # 每次抓 5 年
        try:
            code, msg, d = get(ds, did, f'{y0}-01-01', f'{min(y0 + 4, 2026)}-12-31')
        except Exception as e:
            print(ds, did, y0, 'err', e, flush=True); continue
        print(ds, did, y0, code, msg, len(d), flush=True)
        if code != 200: break
        if len(d): L.append(d)
        time.sleep(1)
    if L:
        D = pd.concat(L, ignore_index=True).drop_duplicates()
        D.to_csv(f'{OUT}/{ds}_{did}.csv.gz', index=False)
        print('→', ds, did, len(D), '筆', D.iloc[0].to_dict() if len(D) else '', flush=True)
open(f'{OUT}/DONE', 'w').write('1')
