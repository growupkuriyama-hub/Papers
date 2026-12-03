# 00 進捗（Project #2：有限の素性と階層的構造認識の境界）

- 依頼：`claude_hierarchy.md`（2026-12-04）
- 担当：Claude Opus 5.5（claude.ai、TCS プロジェクトのセッション）
- ブランチ：`project2/hierarchical-observation-research`（`main` から新規作成。同名ブランチはなかった）
- 対象 `main`：`04b687c40cabd6afaed7520426af65a8aa0ff37d`（2026-12-03T13:31:17Z）。前回報告書と同じ SHA
- 取得日時：2026-12-04 05:36 JST
- 参照専用：`project2/claude-strategy-review`（`f161d5f`）
- `main`・既存論文・既存査読記録・他ブランチは変更していない。マージ・PR・投稿はしていない。

## 状態

- [x] Round 0：基礎監査と新規性（01, 02）
- [x] Round 1：負の定理と最小モデル（04）
- [x] Round 2：正の定理（05）
- [x] Round 3：部分観測（04 N3 として解けた）
- [x] Round 4：自己点検（09。外部の独立査読ではない）
- [x] 採点・判定・次の依頼（10, 11）、統合版 `PROJECT2_HIERARCHICAL_RESEARCH_FULL.md`

## 1. 最も重要な数学的問い

- **日本語**：文脈自由言語に対して分布的代入を安全にする observer が、必ずスタック（双巡回モノイド）型の情報を含まなければならないのはいつか。それは言語の中に標識つきの入れ子（`D_1` 型の配置）があるときに限るか。
- **English**: When must every observer that makes distributional substitution safe for a context-free language carry stack (bicyclic) information, and is this exactly when the language contains a marked nesting (`D_1`-type) configuration?

## 2. 最有力モデル

H1：文字ごとの極性 `ν: Σ → {call, ret, int}` から計算する、括弧の種類を見ない高さ `h_ν: Σ* → B`（双巡回モノイド）と、対象によらない有限の局所型の積。定義と比較は 03。正解の構造を与えず、必要性（N1）と十分性（P1）が両方証明できた点で他のモデルよりよい。

## 3. 証明できた定理（詳細と証明全文）

| 番号 | 内容 | ラベル | 場所 |
|---|---|---|---|
| N1 | `D_1` に安全な合同はすべて統語合同に含まれる（剛性） | PROVED | 04 §1 |
| N1.1 | 有限・可換・群・周期的な像の observer は `D_1` に安全でない | PROVED | 04 §1 |
| N1.2 | `D_k` の各括弧種でも同じ | PROVED | 04 §1 |
| N1.3 | `D_1` を衝突ごと埋め込む言語では、安全な observer の像は `B` を割り算に持つ。if–then はその例 | PROVED | 04 §1 |
| N1.4 | `B` は可換×有限を割らない | PROVED | 04 §1 |
| N2 | 可換×有限の observer は `D_1`・if–then を救えない | PROVED | 04 §2 |
| N3 | `D_k` は「極性つきの高さ×有限」で安全 ⇔ 全括弧の極性が正しい | PROVED | 04 §3 |
| P1 | 括弧の種類は不要（種類なしの高さで `D_k` は安全） | PROVED | 05 §1 |
| P2 | if–then は高さ × 2-局所型で安全 | PROVED | 05 §2 |
| P3 | 混合言語 `L_m` は安全で、RS の外・VPL の外 | PROVED | 05 §3 |
| E1 | TCS #1 の再構成定理の無限 observer への拡張（型有限な対象） | COROLLARY | 05 §4 |
| P4 | 前回の反例 A5-R は Parikh × 形で安全（数える型） | PROVED | 05 §5 |

本当に新規と思われるもの（確認待ち）：N1・N1.3、N3 と P1 の組（必要十分性と「種類は不要」）、P3。

## 4. 反例・失敗ルート・新規性の喪失

- 失敗ルート：Q1 第二種の分離例（04 F1）、「無限 observer の障害は双巡回だけ」の二分法（04 F2：A5-R は数える型、回文は鏡像型の可能性）。
- 新規性の喪失：構造データからの学習（Sakakibara 1992）、木上の分布学習の移送（Kasprzik–Yoshinaka 2011）、分割既知の VPL 学習（PAPNI、V-Star）、E1 の定性的部分（Yoshinaka 2015 の可能性大）。
- 訂正履歴：04 N2 の分離文脈の指数、05 の「認識している」の記述（09 §4）。

## 5. 現在の仮説

- 旗艦候補 F1（入れ子の Andersen 型定理）：`D_1` 埋め込み ⇔ 安全な observer はすべて `B` を割り算に持つ。(⇒) 証明済み、(⇐) 予想。回文が反例になる可能性が高く、修正形が要る（08 §C）。
- 旗艦候補 F2：固定 `ν` での可視 RS の特徴付け。
- 予想 N4：回文の剛性（安全な合同は自明なものだけ）。

## 6. 次に検討する最小命題

回文言語について予想 N4 を証明または反証する（11 課題 1）。

## 7. コードと出力

`code/`：`hier_lib.py`、`check_rigidity_D1.py`、`check_commutative_finite.py`、`check_polarity_Dk.py`、`check_ifthen_characterization.py`、`check_embedding_ifthen.py`、`rec_learner.py`、`rec_mixed.py` と各 `_output.txt`。一覧と範囲は 06。

## 8. 判定と採点

条件付き GO。D 69 点、E 72 点（研究継続の妥当性）。最大インパクト E 75、現時点の成果の価値 E 48（10）。

## 9. 論文にする場合

仮題：*Minimal Hierarchical Observation for Safe Distributional Substitution*。中心定理（証明済みのものだけ）：`D_1` の剛性（N1）、極性の必要十分性と括弧の種類の不要性（N3・P1）、混合クラス（P3）。F1・F2 は abstract に結果として書かない。

## push 記録

| 内容 | commit |
|---|---|
| 進捗記録の開始 | `5815fca` |
| 基礎監査 | `85ee35b` |
| 計算検査（剛性・可換×有限・極性・if–then） | `302a368` |
| 負の結果 N1–N3 | `b1bc207`、訂正 `b6d08f0` |
| 正の結果 P1–P4、E1、学習器の実験 | `5180ad2` |
| 文献と新規性 | `3bf2cc0` |
| N1.3 と検査 | `02d2aeb` |
| モデル比較・計算・言語学・証明義務・N1.4 | `76a60ec` |
| 自己点検・採点・次の依頼 | `7de9a60` |
| 本更新と統合版 | （この commit） |

---

## 第3回（2026-12-04 06:29 JST〜）：最小安全観測の代数理論

- 依頼：`claude_safe_observers_1.md`
- 再開時のブランチ HEAD：`56d50d4a778a67a7e50a81b2016f754e921e98a8`
- 参照 `main`：`04b687c40cabd6afaed7520426af65a8aa0ff37d`（前回と同じ。差分なし）
- 新規ファイルは `12_` 以降、コードは `code/safe-observers/`。既存ファイルは編集しない（本ファイルへの追記を除く）。
- 開始時の未解決事項：F1 (ii)⇒(i)、予想 N4（回文）、F2、新規性確認（Alur ら 2005、Meakin–Sapir 1993、Yoshinaka 2015）

### 第3回の push 記録

| 内容 | commit |
|---|---|
| 再開記録 | `6e7cdba` |
| 回文・`D_k` の実験 | `6744c98` |
| 12 基準監査 | `5b8b1b6` |
| 14 順序理論 O1–O4 | `a2b1848` |
| 15 剛性・Dyck・回文（N4 反証） | `4be3a35` |
| 13 文献・16 有限／正規 | `a2b79ac` |
| 18 学習的帰結 | `b741633` |
| 18 L4 の修正 | `d96b46d` |
| 17 分類表 | `9995583` |
| 19 敵対的監査 | `908b1d0` |
| 20 最終評価 | `23b566c` |
| 統合版 `PROJECT2_SAFE_OBSERVERS_FULL.md` | `d984f8a` |
| 本表の更新 | （この commit） |

- 第3回の判定：**方向転換**（安全合同の束をやめ、Rec 最適な安全 observer に絞る）。採点 F = 64（D 69、E 72）。
- 次回：命題 Q（20 §7）と旗艦主張（20 §6）。依頼文は 20 付録。
