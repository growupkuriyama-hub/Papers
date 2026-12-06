# REPORT（論文11 Round 1、2026-12-06〜07、Claude Opus 5.5）

## 結論（判定：REVISE）
多ソート Σ-文法（Yoshinaka 2015）における型付き特徴標本の「総サイズ」理論を構築し、英語草稿 main.tex（22頁、
pdfLaTeX でエラー・警告なし）にまとめた。すべて同一セッションでの自己検証のみで、著者確認・独立監査は未実施。

## 主な成果（main.tex のラベル）
1. 加法的サイズ（コスト0の演算を許す）での短縮定理 thm:shorten、合同版 thm:congruence、層状化 cor:layered。
   木の場合は論文10の cancellation criterion と完全に一致（新規性は低い）。
2. 特徴標本の総サイズ thm:charsample：個数は Yoshinaka Lemma 3（既知）。総サイズ (n_h+|R^h|) n_h (C+r τ_rep)。
   τ_rep（分布代表）は τ より真に小さくなり得る（ex:detour：τ=2^n, τ_rep=1）。
   観測ソートを型で分割する問題は「忘却演算（コスト0）」で Yoshinaka の単一観測ソートと両立させた。
3. 【新】局所群の相殺 prop:lg-kappa / cor:lg-iff：文字列・タプル・木（半群観測子）で、
   「正の型に制限した cancellation number が有限 ⇔ S∈LG」。Rees 座標に疎な窓（クラスタ）論法を適用。
   これにより CFG（ε なし）と固定 fan-out MCFG で代表サイズが μθ に線形（02-v3・02-v4 と同じ形）。
   ただし fan-out≥2・非可換群では 02-v4 の block-replacement 補題に依存（再証明ではない）。
4. 【新】空成分の反例 prop:empty：fan-out 2 では自明型付け（新単位元つき）でも τ≥2^n。fan-out 1 では無害（lem:emptiness）。
5. 【新・中心】単純 CFTG への持ち上げ（sec:cftg）：
   - 木の型付けがパラメータソートの最小型付けを一意に決める（prop:lift-minimal）。
   - 基本平行移動がすべて全単射なら持ち上げの cancellation number は有限（thm:cftg-poly；
     入れ子の穴を Mirsky で鎖／反鎖に分け、鎖は Sym(A)^行 の零積、反鎖は冪代数の消約で処理）。
   - 文脈平行移動半群 M_h^+ が LG でなければ単項 CFTG で τ 指数（prop:cftg-exp）。
   - 全単射な平行移動を一つでも持つ観測子では二分法（thm:dichotomy）。
     例：定数演算をもつ Z2 上アフィン観測子は RTG では多項式だが CFTG では指数（cor:nonlifting）。
6. 複製は自己同型群型付けでも指数化（ex:copy）、削除は短縮に影響しない（prop:deletion）。
7. 【新】半群観測子：全単射な左右乗法を持つ S では、持ち上げが多項式 ⇔ S が群。右零半群（最右葉を返す観測子）は
   RTG・CFG では多項式（LG）だが、単項単純 CFTG（非厳密 TAG と同じ木言語クラス、Kepser–Rogers 2011）では指数。

## 反証・修正した点
- 文脈を「項」と定義すると CON(d) が無限になる（コスト0の単項演算）。→ 関数表現（Yoshinaka の定義）に修正。
- prop:lg-kappa の初版は、一つの変数の成分が同じ行に近接する場合（merging テンプレート）を見落としていた。→ クラスタで修正。

## 未解決
- q:cftg：全単射な平行移動を持たない観測子での特徴付け。
- CFTG の非持ち上げを学習データの下界（全学習者の特徴標本・locking sequence）にすること。
  障壁：論文10の可逆標的は 1-文脈の代入可能性を満たすとは限らない（research/attempts/D_cftg_lower_bound.md）。
- 下界移送のための署名の構造条件（sec:limits）。

## 依存関係・独立性
- 論文10（未公刊）：§3.2 の語形・共役恒等式、§6.3 の LG 事実 → 付録Aで再証明済み。残る引用は帰属のみ。
- 02-v4 compendium（未公刊）：block-replacement 補題（fan-out≥2・非可換群のみ）。
- #1 の採否に依存しない。

## 再現性
- research/experiments/typed_min_sizes.py（E1, E2：n≤8 で τ=2^n を確認）、lg_window_check.py（Rees 行列半群で無作為検査）。


## Round 2

固定4元観測子の下で、正規木文法の特徴データ量は多項式ですが、単項simple CFTGでは任意の該当学習器のロッキング列に指数サイズの正例木が必要になります。本証明では葉の横穴と幹の穴を最小lift自身が区別します。通常の部分木DAGでも下界が残ります（SLPは対象外）。また、単項署名と、任意アリティ・3状態以下の観測子について、typed thicknessの多項式／指数境界をLGで完全分類しました。こちらは学習データ全体の分類ではありません。

追加: 最小イデアルの像を商に射影する手法で、完全分類を任意アリティの5状態以下まで拡張。6状態・像の重なりがちょうど半分では証明手法が破れる具体例を得たが、その例自体は合同層により持ち上げ後も多項式。一般の6状態は未決着。英文29頁に同期。
