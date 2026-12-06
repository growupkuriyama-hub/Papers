# Progress log

## 2026-12-05 — initialization
- CY-Dから、有限代数的観測の下での木文法の量的理論を独立論文候補として分離。
- main.texに正規木文法・展開木のサイズ・通常厚さ・型別代表長を定義。
- AND/XORの2元observerを使う代表長の厳密な分離例を記録。
- 加法的有限アーベル群のobserverについて、canonical derivationとzero-sum antichainを用いた暫定多項式上界の証明案を記録（独立査読なし）。
- 特徴データへの移送と学習者一般の指数下界は未証明。先行研究の完全監査・計算実験・LaTeXコンパイルは未実施。
- 次の作業: RESEARCH_PLAN.md の順序で定義・証明・新規性を監査する。
- 基点: c0464f4528dec74871435bb438bb93548c03190d。

## 2026-12-05 — Round 1（Claude, ブランチ 10/claude-research-round1-2026-12-05）
- 基点 main = 5650967c931528ff4e1b2e71df46ddaf807884fc。GitHub への push は権限で拒否（session の許可リポジトリ外）。成果は bundle/ZIP で回収。
- main.tex を全面改訂（題目は維持：成果と一致するため）。Theorem A（線形群 observer の代表上界）、Theorem D（2 元二分法、代表長）、Theorem B（再構成と特徴データ上界）、Theorem C（AND observer の学習者一般の指数下界）を完全な証明つきで掲載。
- 原稿の暫定上界（加法的 observer）は監査の結果正しかった。tie-break 不要の証明に置換し改良。
- 依頼書の 3 元下界族は正しいが、より単純な 2 元族に置換。
- 計算確認（solver 対 brute force、上界の反例探索、代入可能性の全列挙、学習器の厳密な言語等価判定）：反例なし。
- 自己査読で記述ミス 3 件修正。判定 CONDITIONAL GO（research/round1/09_FINAL_VERDICT.md）。
- 次の作業：2 元 observer の学習データ二分法、unary なし署名（{a,b,f}）での h_∧ クラスのデータ量。

## 2026-12-05 22:30 — Round 1b（main へ push 後の執筆継続）
- ユーザー指示により main へ push（5650967 → 451fb66、fast-forward）。研究ブランチも同 SHA で push。
- 執筆：結果のまとめ表（表1）、Theorem A の μ 依存の必要性（Prop 3.8、巡回群の族で τ = μ = mq）、学習器の作業例（Example 4.7）、unary 記号 g の役割（Remark 5.6：{a,b,f} での素朴な2構成が代入可能性を壊す明示的証拠）、Open Problem 7.1 を (a) 署名依存性 (b) 一般非 affine に精密化、関連研究に Fernau / López et al. / Besombes–Marion を追加。
- 12頁、警告なしでビルド。計算確認は research/round1/tools/exp_round1b.py。

## 2026-12-05 23:00 — Round 1c
- Open Problem（unary パディングなしの署名 {a,b,f} での h_∧ のデータ量）を否定的に解決：marker 族 M_n で学習者一般の指数下界（Thm 5.9）。M_n は型なしで代入可能（役割の一意性、Lemma 5.8）。
- これにより Prop 3.1 の AND/XOR が同じ署名で学習データでも分離（Cor 5.10）。
- 原稿 14 頁、警告なし。Open Problem 7.1 を「一般 marker 補題による 2 元データ二分法」に更新。

## 2026-12-05 23:40 — Round 1d
- 役割補題（Lem 5.11）と、{a,b,f} 上の 2 元 observer の学習データ二分法（Thm 5.13, Cor 5.14）を証明し本文に追加。非 affine の 8 演算すべてで学習者一般の指数下界。
- 要旨・導入（貢献 4）・表・関連研究・限界・Open Problem 7.1（任意署名と 3 元以上）を更新。16 頁、警告なし。
- 判定を GO（独立論文）に更新（research/round1/09_FINAL_VERDICT.md）。

## 2026-12-05 22:55 — Round 1e
- 2 元 observer の学習データ二分法を任意署名へ拡張（Theorem 5.15, Corollary 5.16）。高い稀値木 β_J を底にして基底項 marker との衝突を回避。
- Open Problem 7.1 を「3 元以上」に更新。17 頁、警告なし。

## 2026-12-05 23:30 — Round 1f
- conjunctive context（Def 5.17）による任意の有限 observer の学習者一般の指数下界（Thm 5.18）、2 元分類との関係（Cor 5.19）。Open 7.1 を一つの代数的問いに集約。19 頁、警告なし。
- 検査コードの列挙上限の不具合を修正し、過去の計算結果を厳密列挙で再確認。

## 2026-12-05 23:50 — Round 1g（Open 7.1 の推進）
- P の十分条件（κ_D, cost ranking）、相対 conjunctive context、判定手続き、3 元・二項演算・全定数の全 19683 演算の計算機援用分類（E 18606 / P 849 / 未解決 228）。21 頁、警告なし。

## 2026-12-06 00:30 — Round 1h
- 新しい上界基準（layered cancellation、congruence criterion）により、3 元・二項演算・全定数の全 19683 observer を完全分類（Theorem 5.21）：E ⇔（相対）conjunctive context。22 頁、警告なし。

## 2026-12-06 — Round 2（Open 7.1 の推進、research/round2/）
- 一般 n 元分類器を作成し 4 元を調査：構造例 14、ランダム 150＋1000、合同互換の標本 5600、分裂拡大 2400、P 表の摂動 288。未認定 0。
- 新定理：アーベル合同は多項式上界を保つ（Thm 3.14、κ_ϑ ≤ 最大類サイズ）、可解 observer は P（Cor 3.15）。
- Σ_3 の全 19683 で P ⇔ 可解（Thm 5.21 に追記）。4 元の標本でも一致。A5 の乗法は P だが非可解なので一般の境界ではない（Open 7.1 を精密化）。
- 24 頁、警告なし。

## 2026-12-06 01:30 — Round 3（research/round3/）
- 逐次アーベル合同を導入し、Theorem 3.14 をアーベル層と群語層の両方に一般化。Lemma 3.16（群語拡大の核は逐次アーベル）。
- Corollary 3.15：逐次可解 ⇒ P（可解な代数、線形群 observer、その反復拡大）。A5 も範囲内。
- Open 7.1 を「conjunctive context なし ⇒ 逐次可解か」に精密化。S3 による群語拡大 200 例で κ_ϑ ≤ 4（付録 (xvii)）。25 頁、警告なし。

## 2026-12-06 02:30 — Round 4（research/round4/）
- 半群 observer の完全分類（Theorem 5.23）：P ⇔ 逐次可解 ⇔ conjunctive context なし ⇔ 全冪等元が最小イデアル内 ⇔ local group。
- 位数 4 以下の全ラベル付き半群（3614 表）で計算確認。完全単純半群（非矩形群を含む）も P。
- 要旨・導入・表 1・What is new・Limitations・Open 7.1・付録 (xviii) を更新。27 頁、警告なし。

## 2026-12-06 03:00 — Round 5（research/round5/）
- 消約的な層の定理（Theorem 3.17）と混合列の系（Corollary 3.18）。全ての quasigroup observer は P。
- 4 元 quasigroup の 2/3 は非可解なのに P：4 元で既に「P ⇔ 可解」は偽。Open 7.1 を合同列の形に更新。
- quasigroup の κ_D を 4–7 次で正確に計算（付録 (xix)）。28 頁、警告なし。

## 2026-12-06 03:30 — Round 5b
- 非可解な 4 元 quasigroup 384 個はすべて単純で、4 変数線形多項式により 1_B が逐次アーベルでないことを確認 → 逐次可解でない。
- Example 3.19（Q4 と (xy)(zw) の明示的反例）。逐次アーベル層と消約的層は独立。付録 (xix) 追記。

## 2026-12-06 14:30 — Round 6（research/round6/）
- 二元 conjunctive context の多項式時間判定（Prop 5.21）。商の context は原像で持ち上がる注意。
- 可換冪等 observer：4 元以下で P ⇔ quasigroup（Prop 5.25、計算機援用）、5・6・9 元の標本でも整合。一般は予想として Open 7.1 に追記。
- 29 頁、警告なし。


## 2026-12-06 — TCS向け改稿・日英同期
- 29頁から19頁へ整理。目標言語対補題と一般下界を主軸とし、重複する個別構成・探索は旧稿に保存。型別代表長の薄い上界・下界、学習データ移送、2元・半群の分類を保持。
- 非全射の場合の適用範囲、相対的連言文脈の根付き化、テンプレートの真部分項、3元計数の二種類の18,582、半群先行研究、更新時間、巡回群例の係数を明確化。
- 日本語本文を作成。英語 pdfLaTeX と日本語 XeLaTeX のPDFは各19頁、参照ラベル47個の番号は一致、未解決参照・欠落文字・はみ出し警告なし。独立の19,683表検算コードとログを収録。投稿・著者承認は未実施。


## 2026-12-06 — 投稿前の関連研究・再現性の追補
- Yoshinaka 2015（§6.1・補題3）、Kasprzik–Yoshinaka 2011（出版社の導入部・刊行情報）、Clark–Kanazawa–Kobele–Yoshinaka 2016（著者公開稿）の比較を日英で補った。López–Sempere–García 2004 は著者公開の全8頁版の p.1660 で補題3.1・定理3.4を確認。
- 付録への誤参照を削除し、Python検証器・19,683表の証明書・実行ログを `research/three-element-certificates/` に収録。独立実装で18,606対1,077と各内訳を再現した。
- 下界をクラス全体に対する集合駆動型の特徴標本と、正例テキストによる同定器のロッキング列中の木の大きさに限定。AI利用開示の草稿を参考文献直前に更新。投稿および著者確認は未実施。
- 日英PDFは各20ページ。番号付き参照47件が一致し、未解決参照や欠落文字・はみ出しなし。


## 2026-12-06 — Claude査読（TCS #1 の R1/R2 観点）
- [reviews/REFEREE_REPORT_2026-12-06_R1R2-style.md](reviews/REFEREE_REPORT_2026-12-06_R1R2-style.md)。判定 Major revision。主要定理に致命的誤りなし。
- 最重要：$\mathcal C_h^{\mathrm{reg}}$ は Fernau 2007 の δ-distinguishable 正規木言語（δ=h）と一致（Thm 4.5(3)）、Fernau2007 は文献表にあるが本文未引用。#2（KuriyamaClass）も未引用。
- 誤り：Prop 3.8 の直前の主張（μ 依存の必要性）を例が示していない（XOR 例で示せる）。Thm 5.5 証明の $S\setminus R'$ は $S'\setminus R'$。
- 独立検証：Σ3 検証器の再現、4元 quasigroup 576/192/384、各例の数値（reviews/scripts/）。
