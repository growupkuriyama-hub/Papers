# Round 2 — Open Problem 7.1（3 元を超える分類）の推進

日付: 2026-12-06（Claude）。ユーザー指示「1で進めてください」「続き進めてください」に基づく。

## 目的
Open Problem 7.1「property P を持たない有限 observer は必ず（相対）conjunctive context を持つか」を 4 元以上で検証し、
証明可能な一般定理を探す。

## 経過
1. 一般 n 元分類器 `tools/classify.py`（E: 絶対/相対 conjunctive context、P: κ_D / cost ranking / congruence / layered）を作成。
   3 元の 400 ランダム表で round1 の分類と不一致 0（回帰テスト、round1 の記録と同じ方法）。
2. 4 元の構造的代数 14 例と 150 ランダム表（`tools/survey4.py`）：未認定 0。
3. Z2 による Z2 の分裂拡大（商 affine、係数が商の値に依存）32768 個から 2400 個を無作為抽出（`tools/survey_ext.py`、8 チャンク×300）：全て P。
   当初の全数走査は 2 CPU では時間がかかりすぎたため中断し、無作為抽出に切り替えた（中断した走査の部分結果は残していない）。
4. P の 4 元表 6 個（Z4 / Z2² 上の affine、ねじれ型 2 個）の 1 成分摂動 288 個（`tools/survey_perturb.py`）：全て相対 conjunctive context を持つ（E）。
5. 観察：P の例はすべて可解（commutator theory の意味）。そこで
   **定理（Abelian layers, main.tex Thm 3.14）**：アーベル合同 ϑ（項条件を線形多項式に制限）では κ_ϑ ≤ 最大類サイズ。
   よって商が P なら元も P。**系 3.15**：（線形）可解な observer は P。証明は短い（下記 01）。
6. 可解性の計算（`tools/solvable.py`）：Σ_3 の全 19683 演算で「P ⇔ 可解」（不一致 0、`exp_solvable3.py`）。
   4 元でも 1000 ランダム、3600（{0,1}|{2,3} 互換・affine 商）、2000（{0,1}|{2}|{3} 互換・可解商）で不一致 0（`exp_solvable4.py`）。
7. ただし一般には「P ⇔ 可解」は偽：A5 の乗法は線形群 observer なので Theorem A により P だが、A5 は単純で 1_B はアーベルでない。
   論文には反例として明記し、Open Problem 7.1 を「アーベル層と群的層の組合せで P が尽くされるか」に精密化。

## 原稿の変更（main.tex、24 頁、警告なし）
- §3.3 末尾：線形多項式・アーベル合同・線形可解の定義、Theorem 3.14（Abelian layers）、Corollary 3.15（可解 ⇒ P、明示的上界）、
  分裂拡大と A5 の注意。
- Theorem 5.21（Σ_3 分類）に「P の 1077 個はちょうど可解なもの」を追加。
- 要旨・導入（貢献 5 項目目）・表 1（線形可解の行）・What is new (e)・Limitations・Open Problem 7.1・付録 (xvi)。
- 文献：Freese–McKenzie 1987、Hobby–McKenzie 1988（いずれも標準的教科書。書誌は記憶に基づくため投稿前に原典で確認すること）。

## 次の候補
- Open 7.1 の精密化版：群的層（Theorem A の線形語演算）とアーベル層を合同列で組み合わせた上界定理。
- 非可解かつ非群的な場合に conjunctive context を構成できるか（TCT の型 3–5 の極小集合からの構成、ただし線形性が障害）。
