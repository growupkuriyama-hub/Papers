# Round 6 — 下界側：二元の conjunctive context と可換冪等 observer

日付: 2026-12-06（Claude）。ユーザー指示「続けてください」に基づく。Round 5 の次の手がかり（下界側の探索）を実施。

## 結果（main.tex、29 頁、警告なし）
- **Proposition 5.21（新、§5.6 の Prop 5.20 の後）**：二元集合 S = {p,p'} 上の conjunctive context の有無は q の多項式時間で判定できる。
  2-context の写像 u∘g(…v1 x…v2 y…) で、v_i は (p,p') の像の対だけが効き、それは基本平行移動を両座標に同時に当てる探索（≤ q² 状態）で尽くせる。
  u の存在は (a,b1,b2,b3) から (p,p',p',p') への到達可能性（≤ q⁴ 状態）。平行移動モノイドを列挙しなくてよい（9 元では 7 万元あった）。
  商の conjunctive context は原像で持ち上がる、という注意も追加。
- Σ_3 の指数的 observer 18606 個のうち 18582 個は二元上の context を持つ（残り 24 個は S = B が必要）。
  分類器のラベル（abs/rel）は最初に見つかった証明書の種類で、「相対のみ」の意味ではない点に注意（論文の 18582/24 は round1 の別集計）。
- **§5.8「Commutative idempotent observers」（新）**：Proposition 5.25（計算機援用）：4 元以下の可換冪等 observer は
  「P ⇔ quasigroup」、そうでなければ conjunctive context あり。3 元で P は −x−y のみ、4 元では 4096 個すべて指数
  （4088 個は二元 context、8 個は 3 元類を持つ合同の商が 2 元半束）。予想：有限の可換冪等 observer は P ⇔ quasigroup。
- Open Problem 7.1 に試験例として可換冪等の族を追記。付録 (xx)。

## 計算（tools/、results/）
- `mixed.py`：判定可能な十分条件（各層が完全な項条件でアーベル、または消約的）。
- `exp_leftq.py`：左 quasigroup（各行が置換）4 元 1000 個：P 13 / E 987、P は全て混合列あり。可換冪等 4 元 1000 個、5 元 300 個：全 E。
- `exp_commidem_all.py`：可換冪等 4 元全 4096：全 E（分類器）。`exp_ci4_ecert.py`：二元 context 4088、商経由 8。
- `exp_ci_semilattice.py`：二元部分集合上の半束多項式（3 元・4 元全数）。
- `conj2.py`（二元 context 探索）、`ecert.py`（商・部分代数への再帰）、`exp_two_section3.py`（Σ_3 で P には一度も発火せず、E の 18582 に発火）。
- `exp_ci_survey.py`：5 元 3000、6 元 1000 の無作為可換冪等表：全て二元 context（quasigroup は含まれず）。
- `exp_ci_ext2.py` / `exp_ci_ext_sections.py`：Z3 の Steiner quasigroup の自分自身による 9 元拡大 20 個：κ_ϑ = ∞、混合列なし、
  全て二元 context あり（E）。κ_D は最初の 3 個で ∞ を確認。全 20 個の計算（`exp_ci_ext_kappaD.py`）は 25 分以上かかったため中断し、論文では κ_ϑ のみ記載。
  9 元で完全分類器は平行移動モノイドが約 7 万元となりメモリ不足で停止（スクリプト削除）。

## 未解決
- 可換冪等の予想の証明（部分代数・商による帰納だけでは「真部分代数も真商も quasigroup だが全体はそうでない」場合が残る）。
