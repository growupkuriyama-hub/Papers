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
- PyTorch: 開始時未導入。CPU 専用 index（download.pytorch.org）は proxy が 403 で拒否（迂回せず）。PyPI の torch 2.15.0（CUDA build）を導入し CPU で使用
- ネットワーク: agent proxy 経由。GitHub は session git proxy 経由で clone 成功（shallow, depth 1）。
- gh CLI: GH_TOKEN 無効（使用しない）。push は session git proxy 経由で成功（各 commit 後に `git ls-remote` で照合）。

## 実験予算（事前設定）
- CPU のみ。1 run あたり数分以内の小型 decoder-only Transformer（≤ 1e5 params）を想定。
- 全実験の合計壁時計予算: 約 3 時間以内を目安（セッション制約により変動）。
- 有料 API・クラウド GPU・大規模モデル取得はしない。

## 進捗ログ
| 時刻 (JST) | 段階 | 内容 | commit |
|---|---|---|---|
| 2026-12-05 19:3x | Stage 0 開始 | clone、branch 作成、環境記録 | (this commit) |
| 19:4x | Stage 0 | archive 管理ファイル・08 競争報告・06 本文の該当節を読む。n-gram/Chang/interval coverage の厳密比較 | ab66a12 |
| 20:1x | Stage 0–3 | 01 asset audit, 02 literature audit, 03 route comparison（A・C 選抜）, 04 formal models, 05 proofs | — |
| 20:3x | Stage 4 | **06_PREREG を実験前に commit** | 97cc261 |
| 20:3x–21:2x | Stage 4 | POS 2160 runs（tf/gru/tfw2）、FUNC pilot（記憶領域、confirmatory 未実施） | 8c8d975 |
| 21:3x | Stage 5 | 08–14、README、FULL、VERIFICATION、bundle/ZIP | (this and next commits) |

## 現在の課題
- FUNC-overlap at scale（GPU 必要）、Conjecture A.6、POS の triple 被覆統制。
- 取得できなかった資料：Tang et al. PLOS ONE 本文、Pruthi らのコード（ライセンス未確認のため取得せず）、Chang/Yang の PDF 後半（抽出上限）、Zhang & Li・Chen の本文（abstract のみ）。
