# S3 — 枠組み・主張の強さ
Theorem B: L748–767,815–858,702–711 から各項一致。C: L753–785,876–893,1009–1034,1109–1121 から一致。D: L1467–1474,1524–1529,1560–1567,1626–1641 と一致。ただし D の strong FCP strictness は strong⊆very weak と witness が strong であることで成立し、weak FKP equality は language class の等式であって grammar 固定でないことを読者に明示する。表の学習行 L250–252 は L1330–1340,1366–1375,1393–1400 と一致。

## I05 OVERCLAIM (L132–138,1694–1695)
「product size ... is the quantity that bounds the data of the primal learners」は向きが不明確。本文は learner 出力の積サイズを data の多項式で上から押さえ、その結果、最小積サイズの下界から data の下界を得ている（L1343–1344,1379–1389）。積サイズの上界から学習データの上界は得ていない。推奨置換: 'The product measure is motivated by the fact that the presentations produced by the reconstruction and primal learners have product size polynomially bounded by their data length. Lower bounds on the minimum product size therefore give data lower bounds for these specific learners.' Conclusion も同じ向きに。

## I06 OVERCLAIM (L1686–1693)
任意の捕捉的一語削除から指数性は出ない。Theorem A は |R| に線形および平方根の下界で、n に指数的なのは |R_n|=2^{Ω(n)} の族だけ。また「only an observer ... falls outside an ideal」は元言語が小さな context presentation を持つ等の仮定（L957–992,1036–1046）を落としている。『For families of capturing deletions with |R_n|=2^{Ω(n)}, ... . If the original languages admit small context presentations and the deleted word is isolated by an observer ideal as in Theorem 6.4, the construction gives a small typed context presentation (with the cost of refinement accounted for).』に。

## I07 OVERCLAIM (L95–97,319–326)
Abstract の 'All numbered results except one cited fact are formalised in Lean 4' は新 Remark 5.3 が未形式化であるという本文自身の記述と矛盾。新 Theorem A の総長一般形も記録上未検証。Lean の原典をこの監査で再実行していない。『The core technical results have accompanying Lean 4 formalizations; the newly stated general corollary and the arithmetic count are not yet formalized as separate statements.』等に正確化。

## I08 OVERCLAIM (L65–66,80–95)
題名自体は二種類の確立した gap（積、および固定 mark observer 下の total）があり許容。Abstract の最後に 'No exponential separation in total length is established without an observer: both kinds have exponential lower bounds in that regime.' を追加。積は production を無視するため conventional encoding succinctness ではない。題名は維持可能、より厳密なら 'Product-Measure Gaps and Observer-Dependent Total Length'。L89–90 の 'tight up to O(n)' は kernel product にのみ掛ける。

## I09 MINOR (L132–138,568–584)
product size は formal definition 内に数式として入れる。total length は symbol-count cost であって bit complexity ではなく observer, type table, initial set, alphabet encoding を除外（L583–584）。固定 alphabet・固定 observer の比較、nonterminal renaming の符号化では O(log |N|) overhead があり指数 vs 多項式は保持される旨を記す。任意に巨大な observer を無料にした最適化とは区別。IJFCS では total-length gap を第一の結果にし、product は learner-specific trade-off とするのが強い。

## I10 MINOR (L282–286)
D の strictness はある indicator（しかも context と kernel の witness は異なる alphabet・indicator）についてで、全ての indicator についてではない。'There exist two-element indicator typings ... witnessing strictness on each side, for every k≥1' に。weak FCP の k=1 は open と付記。