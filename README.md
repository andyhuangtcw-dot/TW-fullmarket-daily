# 美股全市場每日自動分析

每個交易日美股收盤後，GitHub Actions 自動跑全美股（股價≥10、成交金額≥1000萬美元，約 2000～3000 檔），
算出 🧭 依局勢配置，寄 Email（摘要＋Excel＋進度檔）。

## 排程（台灣時間，週二～週六）
| 時間 | 作用 |
|---|---|
| 07:30 | 主排程：開始分析 |
| 10:00、12:30 | 備援：上一次超時／中斷／資料還沒到就接著跑；已寄出就直接結束 |

- 每 200 檔存一次進度到 `state/`，並 commit 回 repo；中斷後下一次排程自動接續，不用手動下載。
- 美股休市日（FMP 沒有當天收盤）自動跳過。
- Actions 頁面也可以手動執行（Run workflow，可勾「強制執行」）。

## 第一次設定
1. 建立 **私人（Private）** repo，上傳這個資料夾全部檔案（含 `.github/workflows/`）。
2. Settings → Secrets and variables → Actions → New repository secret，新增：
   - `FMP_API_KEY`：FMP 的 API Key
   - `GMAIL_USER`：寄件 Gmail 帳號
   - `GMAIL_APP_PASSWORD`：Gmail「應用程式密碼」（16 碼，不是登入密碼；跟台股日報用的同一組即可）
   - `MAIL_TO`：收件人（多個用逗號分隔）
3. Settings → Actions → General → Workflow permissions 選 **Read and write permissions**（才能把進度檔存回 repo）。
4. Actions → 「美股全市場每日分析」→ Run workflow → 勾「強制執行」先手動跑一次測試。

## 信裡有什麼
- 🧭 今天的局勢（空頭／科技領漲／科技轉弱）、SPY 200 日線、QQQ 相對 SPY、VIX、恐慌／過熱提示
- 本月配置兩版：核心全市場前10（預設）、S&P＋NDX 前5（資金少／省手續費）
- 因子選股全市場前20、S&P＋NDX 前10、本月建議候選股
- 附件：Excel、進度檔 `.json.gz`（上傳到 App「📁 從進度檔接續／合併」→ 按開始，只重跑候選股，就能在 App 看完整結果）

## 注意
- `stock_analyzer_us_poc.py` 是 App 的同一份程式；App 更新後把新版也覆蓋到這個 repo，規則才會一致。
- 自動跑和手動用 App 共用同一把 FMP Key（每分鐘上限），跑的時候（約台灣 07:30～10:00）盡量不要同時用 App。
  要調整每分鐘上限：在 workflow 的 env 加 `FMP_RATE`（預設 280）。
- 一次最多跑 320 分鐘（`MAX_MINUTES`），超過就存檔，交給下一次排程接續。
