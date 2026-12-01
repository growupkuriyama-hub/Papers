# S4 — 関連研究
2026-12-01 web 検索による書誌照合。L1989–2003 の三件は正しい。
- Filmus (2011), IPL 111(18):895–898, DOI https://doi.org/10.1016/j.ipl.2011.06.006 （https://cris.technion.ac.il/en/publications/lower-bounds-for-context-free-grammars/）。有限言語を生成する任意の CFG の size の指数下界を与える。
- Holzer & Kutrib (2011), Information and Computation 209(3):456–470 （https://www.sciencedirect.com/science/article/pii/S0890540110001999）。有限オートマトンの survey であって CFG 専論ではない。
- Meyer & Fischer (1971), SWAT 188–191, DOI https://doi.org/10.1109/SWAT.1971.11 （https://dblp.uni-trier.de/rec/conf/focs/MeyerF71.html）。

## I11 OVERCLAIM (L315–317)
対比は半分正しいが 'ours bound not the grammar but the witnesses attached to it, and they hold for grammars of every size' は witness-only lower bound と読める。L852–855 の listing grammar は κ=2n+1 で反例。普遍なのは trade-off と combined total length、κ 下界は ρ|N| が多項式の場合（L856–858）。提案: 'Unlike lower bounds on the size of a CFG itself, our bounds concern the joint cost of a CFG and explicit witnesses. In fact, M_n has a linear-size CFG; the lower bound on kernel length is conditional on the other grammar parameters, while the product and total-length bounds hold for all presentations.'

## I12 MISSING-REF (L108–112,289–317)
最低限、有限言語の production complexity を直接扱う文献と smallest grammar problem を明示的に区別すること。以下は実在を検索確認した候補（全文の定理比較までは未実施）。
1. W. Bucher, H. A. Maurer, D. Wotschke, Concise description of finite languages, TCS 14(3):227–246 (1981). https://www.sciencedirect.com/science/article/pii/030439758190044X — production 数の古典的比較。優先度最高。
2. S. Hetzl, S. Wolfsteiner, On the cover complexity of finite languages, TCS 798:109–125 (2019). https://dblp1.uni-trier.de/rec/journals/tcs/HetzlW19.html — exact generation と有限 cover を区別。
3. M. Charikar et al., The smallest grammar problem, IEEE Trans. Inf. Theory 51(7):2554–2576 (2005). https://doi.org/10.1109/TIT.2005.850116 — singleton language の圧縮。核語を圧縮して数える研究は本稿の explicit length と別。
4. K. Ellul, B. Krawetz, J. Shallit, M.-w. Wang, Regular expressions: New results and open problems, JALC 10(4):407–437 (2005). https://dblp.org/db/journals/jalc/jalc10.html — Filmus の先行する permutation CFG 下界。
5. S. Wolfsteiner, Grammatical complexity of finite languages, doctoral dissertation, TU Wien (2020). https://doi.org/10.34726/hss.2020.80501 — exact/cover/scattered complexity の文献入口。

L307–310 'none bounds ...' は引用した論文に限定しても scope の明示を推奨。CEH2010 の CBFG kernel cardinality と本稿の長さの trade-off は異なる。新規性の世界初断定は網羅検索をしていないため避ける。