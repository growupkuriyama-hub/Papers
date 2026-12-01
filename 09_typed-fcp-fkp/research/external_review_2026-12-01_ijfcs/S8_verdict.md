# S8 — 総合判定
**Major Revision（投稿前の模擬査読として。主要定理の反例によるものではない） / 79点。**
対象 main.tex blob 967c709d5f4c95443a6dcb8b41d69b335f4f7e30、審査開始 HEAD 281a216c43266ca4b8450522da24c7db9506c51b。
 
| 観点 | 100点換算 | 理由 |
|---|---:|---|
| 正しさ | 92 | A の境界例を含む証明は成立、Remark 5.3 も一致。旧 proof 環境の一致を確認。ただし Lean・pdfLaTeX 再実行なし。 |
| 新規性 | 76 | explicit witnesses の joint cost、固定観測子の全核下界と context 上界が良い。先行研究との比較を拡充すべき。 |
| 重要性 | 72 | general capture と observer-dependent gap に意味あり。untyped total-length separation は未解決、学習下界は指定アルゴリズム限定。 |
| 書き方 | 68 | 結論・Filmus 対比・Lean 記載の過剰、尺度の動機・前方参照、Abstract 規定違反。 |
| IJFCS との合致 | 87 | formal languages, descriptional complexity, learning theory に適合。ただし誌面とAI規程確認が必要。 |
| 総合 | **79** | 等重み平均。採択確率ではない。 |
 
I01–I20: FALSE 0、GAP 2、OVERCLAIM 5、MISSING-REF 1、MINOR 12。これは今回の優先範囲の結果であり全証明の独立検証を保証しない。
 
## 投稿前に直すべき順（10件）
1. I01: general capture total-length corollary を独立化、T=ε,R=ε を含む証明、Lean の対応追加。
2. I11: Filmus との対比を joint cost に限定。witness-only universal lower bound は listing grammar で否定される。
3. I06: Conclusion の一般一語削除の指数性・ideal の仮定脱落を直す。
4. I05: product measure と learner data の論理方向を修正。
5. I07: Lean の検証済み statement の範囲を正確に（I17 の差分記録も修正）。
6. I08/I09: Abstract で untyped total gap open と明記、fixed observer・symbol count の前提を強調。
7. I12: finite-language grammatical complexity の古典・新しい文献を対比。
8. I18: Abstract を200語未満、引用なしに。
9. I19: ws-ijfcs へ移行、表の再組版・番号・参考文献・付録順を修正し、独立コンパイル。
10. I20: AI利用規程を公式ページまたは編集部で確認、Lean/reproduction instructions を整備。
 
## 査読者としての総括
中心に据えるべきは Theorem A の一般 capture 原理と Theorem C(iii) の固定二元 observer の総長分離である。B は conventional full encoding separation ではなく learner-oriented parameter trade-off として従属させる。この整理で論文の学術的意義が明確になる。大幅な数学の作り直しや新たな分離定理を採択の必須条件とする必要はない。I01 の系は既存証明の短い抽出で解決できる。追加研究として untyped total-length 指数の決定は価値が高いが、未解決と明言すれば現稿の採択条件ではない。
 
## 残存制約
GitHub TeX と記録の取得・全環境比較は成功。ローカル git DNS 不通により対象ソースの完全なローカル取得と pdfLaTeX 再実行未達。原稿 PDF 未閲覧、Lean 未実行。文献は実在・書誌・要旨を確認し、全定理比較・全先行研究網羅はしていない。公式 IJFCS typesetting PDF は確認済み、submission/AI policy HTML は403等で取得不可。全指摘は original main.tex の物理行番号。原稿そのものは変更しない。
