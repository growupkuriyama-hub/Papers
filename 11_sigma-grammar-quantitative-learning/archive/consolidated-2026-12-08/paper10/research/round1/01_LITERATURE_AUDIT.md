# 01 — 文献監査（Round 1, 2026-12-05）

方針：取得範囲を明記。本文未取得のものは「未取得」。新規性は確定しない。

| # | 文献 | 取得範囲 | 関連する定義・定理 | 今回との差 |
|---|---|---|---|---|
| 1 | R. Yoshinaka, General Perspective on Distributionally Learnable Classes, MoL 2015, pp. 87–98, doi:10.3115/v1/W15-2308, https://aclanthology.org/W15-2308/ | PDF を WebFetch（要約モデル経由、全文精読ではない） | Σ-grammar G=⟨N,σ,F,P,I⟩、規則 X₀←f⟨X₁..Xn⟩、substructure/context は導出の yield。Definition 1 substitutable（Clark–Eyraud 型）。Theorem 1：substitutable Σ-languages は正例から極限同定可能。Lemma 3：特徴集合 D* は各非終端・各規則に一例、\|D*\| ≤ \|P*\|+\|N*\|。Assumptions 1–7（多項式時間の分解・合成、arity 有界、yield サイズが導出サイズの多項式 等）。RTG は明示的事例として扱われていない（要約による）。1-hole 導出文脈は扱われる。 | 本論文の B1/B2（型付き再構成と特徴標本）は Theorem 1 / Lemma 3 の**型付き・木版の直接特殊化に近い**。新しいのは ①observer による型付き代入可能性、②総ノード数の明示的上界（τ 経由）、③代数構造による τ の多項式性（Part A）、④学習者一般の指数下界（Part C）。Theorem 1 の証明全体は未精読。 |
| 2 | A. Clark, R. Eyraud, Polynomial Identification in the Limit of Substitutable Context-free Languages, JMLR 8 (2007) 1725–1745 | 書誌・要旨のみ確認（本文未取得） | 多項式特徴集合による polynomial identification in the limit。 | 文字列・非型付き。set-driven 再構成の原型。 |
| 3 | A. Clark, M. Kanazawa, G. Kobele, R. Yoshinaka, Distributional Learning of Some Nonlinear Tree Grammars, Fundamenta Informaticae (2016), DOI 10.3233/FI-2016-1391（NII TR 2015-004E） | 検索結果の要旨断片のみ（本文未取得） | 非線形木文法（parallel RTG, IO CFTG）の分布学習。substructure/context 抽出が問題。 | 本論文は**線形（正規）木文法のみ**。非線形の議論は扱わない。 |
| 4 | M. Kanazawa, R. Yoshinaka, Distributional Learning and Context/Substructure Enumerability in Nonlinear Tree Grammars (FG 2015) | 未取得 | 列挙可能性 | 背景のみ。介入しない。 |
| 5 | A. Kasprzik, R. Yoshinaka, Distributional learning of simple context-free tree grammars, ALT 2011, LNCS 6925, doi:10.1007/978-3-642-24412-4_31 | 要旨のみ | CFG の分布学習技法を simple CFTG に適用。 | 木の substitutable 学習の先行例。RTG は simple CFTG の特殊ケースとみなせる可能性 → **非型付き木代入可能クラスの学習可能性自体は既知とみなすべき**。量的下界・observer は扱っていないと思われるが未確認。 |
| 6 | D. López, J. M. Sempere, P. García, Inference of reversible tree languages, IEEE TSMC-B 34(4) (2004) 1658–1665 | 書誌のみ（Kasprzik–Yoshinaka 参考文献から） | reversible tree languages | 未取得。 |
| 7 | J. Besombes, J.-Y. Marion, Learning tree languages from positive examples and membership queries, TCS 382 (2007) 183–197 | 要旨のみ | 正例＋所属質問で全正規木言語 | 学習モデルが異なる（所属質問あり）。 |
| 8 | H. Fernau, Learning tree languages from text, RAIRO-ITA (2007) | 要旨のみ | 正例からの正規木言語の部分クラス | 未取得。 |
| 9 | TATA（Comon et al., Tree Automata Techniques and Applications） | 未取得・版未確認 | 積構成、空判定 | **本文では TATA の定理番号を引用しない**。必要な事実（積文法、最短木の高さ bound）は自足的に証明する。 |
| 10 | Davenport 定数（例：arXiv 2109.10300 の定義節, arXiv 2401.04607 の非可換版） | 定義の確認のみ | D(H)：任意の長さ ≥ D(H) の列が非空零和部分列を持つ最小長。D(H) ≤ \|H\|。非可換群の small/large Davenport 定数 | Part A で D(H)−1 への改良に使用。証明は自足的（\|H\| 版は鳩の巣、D(H) 版は定義そのもの）。 |
| 11 | 02-v3（本リポジトリ） | 該当節を読了：abstract、Prop. rare-type（行 597–）、3文字倍増族、LG 境界 | 文字列での rare-type 下界（L∖m が同クラス、任意 set-driven）。U_1 typing で指数データ。LG ⇔ 多項式。 | **Part C の下界論法は 02-v3 Prop. rare-type の木版**。新しいのは、木の分岐により「型1の葉記号が1つだけ」の U_1 型 observer でも指数下界が出る点（文字列の Theorem B と対照）。 |
| 12 | 02-v4（本リポジトリ） | Def. characteristic sample, Prop. rare-type (行 1361–) | 特徴標本の定義（本論文と同一）、rare-type | 定義を共有。 |

## 検索したが特定できなかったもの
- 「有限代数の値制約付き最短木」「群ラベル付き木文法の最短導出に対する零和論法」を直接扱う文献は、検索（3クエリ）では見つからなかった。群ラベル付きグラフの零和問題（Weißauer, arXiv 1610.04407 等）や one-counter automata の最短語（arXiv 1510.05460）は近い話題だが、木文法の型付き代表の多項式上界ではない。**見つからなかったことは新規性の証拠ではない。**
- 重み付き木オートマトン（WTA）の最短導出の文献は未精査。

## 新規性の暫定評価
- B1/B2：既知の直接特殊化（Yoshinaka 2015 Thm 1 / Lemma 3、Kasprzik–Yoshinaka 2011、02 系列の型付き再構成）。技術的移送補題として扱う。
- Part C の論法：02-v3 Prop. rare-type の木版。族そのもの（2元 AND observer、θ = n+1）は 02 の文字列族とは別物で、文字列の「型1の文字が1つなら多項式」との対照は木特有。
- Part A：零和/Davenport 論法を木の型付き代表に用いること自体の新規性は未確定（既存の pumping/零和の合成として既知の可能性あり）。非可換群の線形語演算への拡張は今回の作業での新しい観察だが、先行研究の未確認。

## Round 1e 追記（2026-12-05 23:00 JST）：役割補題の既知性
- D. López, J. M. Sempere, P. García, Inference of Reversible Tree Languages, IEEE TSMC-B 34(4) (2004) 1658–1665。PDF（https://personales.upv.es/jsempere/papers/LSG04.pdf）を WebFetch（要約モデル経由、記号が一部文字化け）。
  - 0-可逆木オートマトン＝reset-free（Sakakibara の概念）かつ最終状態が高々一つ。k-可逆言語の文脈による特徴付け（Theorem 3.4）。Lemma 3.1 は Sakakibara による 0-可逆オートマトンの文脈補題。substitutable という語は使っていない。
  - 判定：本文 Lemma 5.11（役割補題）は (D)=決定性、(R)=reset-free にあたり、**本質的に既知**。本文 Remark 5.12 で帰属を明記し、priority claim から外した。
- Y. Sakakibara, Efficient learning of context-free grammars from positive structural examples, Information and Computation 97(1) (1992) 23–60：本文に引用（書誌は既知の標準情報、本文未取得）。
