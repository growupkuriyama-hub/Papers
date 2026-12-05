# 00_PROGRESS — Project #2 LLM Track, Round 1

## 基本情報
- Repository: `growupkuriyama-hub/Papers` (clone: `https://github.com/growupkuriyama-hub/papers`)
- Base: `origin/main` = `ac993f8942c68b6fa0453e7b01e3bbcd0b44e1dc`（2026-12-05 19:2x JST 実測。依頼文の参考値と一致）
- Branch: `project2/llm-research-assets-round1`（新規。リモートに同名ブランチ無しを `git ls-remote` で確認）
- 作業ディレクトリ: `research/project2-llm-research-assets/round1/`
- main・既存ブランチ・`project2-research-archive/` は変更しない。

## 環境（実測）
- CPU: Intel Xeon, 2 vCPU；RAM 7 GiB；GPU なし（nvidia-smi 不在）；ディスク空き約 61 GB
- Python 3.13.18；numpy 2.5.3, scipy 1.18.1, pandas 3.0.5, networkx 3.7
- PyTorch: 開始時未導入 → CPU wheel を pip で導入中（結果は下に追記）
- ネットワーク: agent proxy 経由。GitHub は session git proxy 経由で clone 成功（shallow, depth 1）。
- gh CLI: GH_TOKEN 無効（使用しない）。push は git proxy 経由で試行（結果を下に記録）。

## 実験予算（事前設定）
- CPU のみ。1 run あたり数分以内の小型 decoder-only Transformer（≤ 1e5 params）を想定。
- 全実験の合計壁時計予算: 約 3 時間以内を目安（セッション制約により変動）。
- 有料 API・クラウド GPU・大規模モデル取得はしない。

## 進捗ログ
| 時刻 (JST) | 段階 | 内容 | commit |
|---|---|---|---|
| 2026-12-05 19:3x | Stage 0 開始 | clone、branch 作成、環境記録 | (this commit) |
