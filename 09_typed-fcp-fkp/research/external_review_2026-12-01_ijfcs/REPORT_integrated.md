# 独立模擬査読報告書 — 論文09 IJFCS版

**2026-12-01｜判定：Major Revision｜総合 79/100**

対象：*Context versus Kernel Presentations of Context-Free Languages: Succinctness Gaps and Finite Observation*

- Repository: `growupkuriyama-hub/Papers`
- Branch: `09/ijfcs-restructure-2026-12-01`
- 査読時の HEAD: `281a216c43266ca4b8450522da24c7db9506c51b`
- 対象 `09_typed-fcp-fkp/main.tex` blob: `967c709d5f4c95443a6dcb8b41d69b335f4f7e30`
- 比較旧版: `db41d9d`, blob `81702bbe4f86326d2b7b518e42ca3ede73e2b734`
- [GitHub上の節別報告・FINDINGS.csv・PROGRESS.md](https://github.com/growupkuriyama-hub/Papers/tree/09/ijfcs-restructure-2026-12-01/09_typed-fcp-fkp/research/external_review_2026-12-01_ijfcs)

本書は指定 S0–S8 の統合報告。節別の詳細報告は上記ディレクトリに、各節終了ごとに独立した commit として push した。原稿自体は変更していない。以下の行番号はすべて査読開始時に固定した新版 TeX の物理行番号であり、組版 PDF の行番号ではない。

## 総評

新しい Theorem A の二つの下界は、既存の capture lemma と最小導出木の議論から、空語の境界事例も含めて導ける。Remark 5.3 の算術も正しい。今回の組み替えによる主要定理の反例は発見しなかった。最大の問題は数学そのものより、得られた結果を記述量の理論としてどのように述べているかにある。

特に、生成規則の数を無視した product measure と、全規則・全証人を数える total length を区別しなければならない。固定された二元観測子のもとでの総長の指数分離は真正の重要な成果である。一方、観測子なしでは両側とも指数下界があり、両側の最適値に指数分離があるかは未決である。この区別を Abstract、Introduction、Conclusion のすべてで徹底することを勧める。

また、Filmus の下界との対比は、核語の長さだけを文法の大きさに依存せず下から押さえているかのように読める。これは本稿自身の listing grammar と整合しない。正確な主張は文法と明示的証人の共同費用に対する普遍下界である。

**制約:** GitHub から新旧 TeX 全文と組み替え記録を取得し、機械比較を実施した。ローカル git は DNS 不通であり、pdfLaTeX の実行ファイルは確認できたものの、完全なソースをローカルへ移送して再コンパイルすることはできなかった。原稿 PDF の紙面検査・Lean の再実行も未実施。IJFCS 公式組版ガイドの PDF は取得し紙面も確認したが、公式投稿規程と AI position statement の HTML はアクセス不能だった。したがって、全証明の独立検証、正式規程への完全適合、採択可能性を保証する報告ではない。

## S0 — 準備

新稿は2007行、旧稿は2029行（末尾空行込み）。組み替え記録と実ソースの見出しは以下のように対応する。

| 新版 | 行 | 旧版 |
|---|---:|---|
| §1 Introduction | 105 | §1、全面改稿 |
| §2 Preliminaries | 340 | §2、§4冒頭 |
| §3 Typed closures | 514 | §3、学習器を除く |
| §4 General lower bound | 624 | §4 capture以降・reverse |
| §5 Upper bounds and contrasts | 742 | §4 upper・contrast |
| §6 Total length and observer | 944 | §6後半 |
| §7 Learning algorithms | 1214 | §2、§3、§5 |
| §8 Refining the observer | 1461 | §6前半 |
| §9 Open problems | 1644 | §7 |
| §10 Conclusion | 1685 | §8 |
| Appendix | 1732 | Appendix |

組み替え記録には25頁・未定義参照なしとあるが、これは著者側の記録である。本査読では再コンパイルできていない。S6 の静的解析では未定義の `ref`, `eqref`, `pageref` は0件。

## S1 — Theorem A：一般の核下界

**数理判定：成立。独立系の追加が必要。**

### 積の下界

L653–669 の一語削除補題は正しい。$w=RT^\circ\in L$、$T\ne T^\circ$、$RT\in L$ とし、任意の $y$ に対して $yT\in L$ なら $yT^\circ\in L$ と仮定する。$L'=L\setminus\{w\}$ とすると、右消去則により

$$\{y:yT\in L',\ yT^\circ\notin L'\}=\{R\}.$$

L632–650：$RT=pxq$ の導出木で $x$ が $R$ 内にある非終端 $B$ の yield なら、$q=q_0T$ と書ける。SPP により $pK_Bq\subseteq L'$。$x\in K_B^{\rhd\lhd}$ だが $pxq_0T^\circ\notin L'$ なので、ある $e\in K_B$ は $peq_0T^\circ\notin L'$。同時に $peq_0T\in L'$ だから capture の一意性より $peq_0=R=pxq_0$、すなわち $e=x$。これが核捕捉の本質である。

L672–700：最小ノード数の導出木を選ぶ。祖先と子孫に同じ非終端が現れれば、間の周辺語が非空の場合は pumping により有限性と矛盾し、空の場合は木を縮約できる。よって切断を跨ぐ chain nodes は相異なる非終端の経路で、高々 $|N|$ 個。各 RHS の終端または左側部分木で $R$ を覆う。各部分木の yield は捕捉された核語なので、各 piece の長さは高々 $\max(\kappa,1)$。したがって

$$|R|\le \rho |N|\max(\kappa,1).$$

型付きの場合は L597–621 の Kernel Reduction Lemma により、同一の文法・核集合を保ったまま untyped SPP を得る。したがって同一尺度で下界が成立する。

### 総長の下界と境界事例

$R=\epsilon$ は右辺0で自明。$T=\epsilon$ かつ $R\ne\epsilon$ の場合、根自体が捕捉され $R\in K_S$。従って $\kappa\ge |R|$、また非空語を生成するため $\rho\ge1$、$|N|\ge1$。総長は核の寄与だけで $|R|+1\ge2\sqrt{|R|}$。

両方非空の場合、切断を跨ぐ相異なる production の RHS 長合計を $q$ とする。上記被覆から

$$|R|\le q\max(\kappa,1).$$

有限言語かつ非空 alphabet では $\emptyset^{\rhd\lhd}=\emptyset$。$L'$ は $RT$ を含むので全核集合が空ではありえない。核語が空語だけでも一語分の $+1$ が数えられる。よって production と核の寄与は別々に数えられ、

$$\Lambda\ge q+\max(\kappa,1)\ge 2\sqrt{q\max(\kappa,1)}\ge 2\sqrt{|R|}.$$

ここで重要なのは「非空の核集合」が存在することであり、「非空語が核に存在する」ことを必要としない点である。

### I01 — GAP（L149–156, 1036–1055）

Theorem A は Theorem 6.4 の statement からは直接導けない。同定理には ideal restriction の追加仮定がある。一般下界は成立するので、L700 の後に以下の系を挿入して参照することを提案する。

```latex
\begin{corollary}[Total length under capture]\label{cor:capture-total}
Under the hypotheses of Theorem~\ref{thm:general-lower}, every kernel
presentation of $L'$, untyped or typed under any observer, has total
length at least $2\sqrt{|R|}$.
\end{corollary}
\begin{proof}
By Lemma~\ref{lem:reduction} it suffices to treat the untyped case.
If $R=\eps$ the claim is trivial. If $T=\eps$, capture at the root
gives a kernel word $R$, whose contribution is $|R|+1\ge2\sqrt{|R|}$.
Otherwise let $q$ be the sum of RHS lengths of the distinct chain
productions in the proof of Theorem~\ref{thm:general-lower}.
Then $|R|\le q\max(\kappa,1)$. Some kernel set is nonempty, since
$L'$ is finite and contains $z$ and $\emptyset\RL=\emptyset$.
Thus the total length is at least $q+\max(\kappa,1)\ge2\sqrt{|R|}$.
\end{proof}
```

Theorem A の引用をこの系と Lemma one-word / Theorem general-lower に変更。Prop 6.3, Theorem 6.4 では重複する証明をこの系への参照に置き換えられる。Lean に独立系を追加して検証することを推奨（本査読では未実行）。

### I02 — MINOR（L680–682, 1025–1027）

$T=\epsilon$ の積の証明で $\rho\ge1$ を補う。`some kernel is nonempty` は `at least one kernel set is nonempty` にする。

## S2 — Remark 5.3 と総長の比較

**判定：算術は一致。**

L480–486, 753–767, 782–785, 861–873。

$$\begin{aligned}
\sum_{i=0}^{n-1}(|w_i^*|+1)&=3(2^n-1)-n,\\
\sum_{i=1}^{n}(|u_i|+1)&=n(n+1)+2n,\\
\text{核語の合計}&=3\cdot2^n+n^2+2n-3.
\end{aligned}$$

規則寄与も正しい。より厳密には、type 1 の lexical rule は2、残りの二項規則は各5。type $\zeta$ の $i=1$ の unary rule は4、$i\ge2$ の3 binary・2 unary の合計は各23。従って

$$P(H_n)=2+5(n-1)+4+23(n-1)=28n-22\le5(6n-4).$$

指定された $H_n$ 核表示の総長は厳密に

$$\boxed{3\cdot2^n+n^2+30n-25}.$$

これは最適値ではなく特定の構成の費用である。

$F_n$ の start rules は各深さ $d$ に $2^d$ 個、RHS 長 $3d+3$。その総寄与は $\sum_{d<n}(3d+4)2^d=(3n-2)2^n+2$。内部規則は $9(n-1)+2$、文脈は $n^2+2n+1$。従って総長は

$$\Lambda(F_n)=(3n-2)2^n+n^2+11n-4=\Theta(n2^n).$$

### 最適総長に関して何が分かっているか

$r_n=3\cdot2^n-n-5$ とする。

| 表示 | 下界（全表示） | 上界（特定構成） |
|---|---|---|
| untyped context | $2^{n/2}$ | $\Theta(n2^n)$ |
| untyped kernel | $2\sqrt{r_n}$ | $3\cdot2^n+O(n^2)$ |
| $s_U$-typed context | — | $O(n^2)$ |
| arbitrary observer typed kernel | $2\sqrt{r_n}$ | 観測子による |

$2\sqrt{r_n}\ge2^{n/2}$ は $n\ge2$ で成立（$11\cdot2^n-4n-20>0$）。Introduction と Open Problem 9.1 はこの意味で整合する。**untyped の総長について、どちらが小さいかさえ最適値としては未決である。**

### I03 — MINOR（L238–252）

Table 1 の L_n の O(n²) は両尺度で成立するが、各欄で尺度を明記する。`kernels, any observer` 行の L_n 側は $s_U$ のみの主張。M_n 側の `same lower bounds` も product/total の両方を明記。Rec_s は characteristic-data bounds に限定し、任意の Gold learner の収束下界と誤読させない。学習行の数式は L1330–1340,1366–1375,1393–1400 と一致。

### I04 — MINOR（L861–872）

Remark 5.3 は正しい。規則の厳密寄与28n−22を追加すると再現しやすい。最適値の表現は `Ω(2^{n/2}) and O(2^n)` と明確にする。

## S3 — 枠組みと主張の強さ

B の各項は L748–767,815–858,702–711 と一致。C は L753–785,876–893,1009–1034,1109–1121 と一致。D は L1467–1474,1524–1529,1560–1567,1626–1641 と一致。D の強い FCP の strictness は witness が strong で、粗い typing では very weak すら成立しないことから従う。weak FKP の等式は文法を固定した等式ではなく言語クラスの等式である。

### I05 — OVERCLAIM（L132–138,1694–1695）

product size が data を上から押さえるというような書き方は不正確。本文で証明しているのは learner の出力の product size が data length の多項式以下であり、したがって最小 product size の下界から data の下界が従う、という向きである（L1343–1344,1379–1389）。

```diff
- it is the quantity that bounds the data of the primal learners
+ it is motivated by the fact that the presentations produced by the
+ reconstruction and primal learners have product size polynomially bounded
+ by their data length. Lower bounds on the minimum product size therefore
+ give data lower bounds for these specific learners.
```

### I06 — OVERCLAIM（L1686–1693）

任意の捕捉的一語削除が指数下界を生むわけではない。一般形は $|R|$ に対する線形・平方根下界である。指数的になるのは $|R_n|=2^{\Omega(n)}$ となる族の場合。また、context upper bound には元言語の小さい context presentation と ideal restriction の仮定が必要。

推奨置換：

> For families of capturing deletions with exponentially growing captured prefixes, every kernel presentation has exponential product size and total length. If the original languages admit small context presentations and the deleted word is isolated by an observer ideal as in Theorem 6.4, the construction gives a small typed context presentation, with the cost of refinement accounted for.

### I07 — OVERCLAIM（L95–97,319–326）

Abstract の `All numbered results except one cited fact are formalised in Lean 4` は Remark 5.3 が未形式化という本文の記述に反する。新 Theorem A の一般総長形も独立 statement としては未形式化と記録にある。

> The core technical results have accompanying Lean 4 formalizations; the newly stated general total-length corollary and arithmetic count are not yet formalized as separate statements.

実際の Lean 対応表と照合して最終文言を決めること。AI 査読は人間による査読と同一ではない。

### I08 — OVERCLAIM（L65–66,80–95）

題名の Succinctness Gaps 自体は固定観測子下の総長分離が存在するため許容される。ただし product measure を通常の符号化長と取り違えないようにし、Abstract に次を明記する。

> Without an observer, both kinds of presentation have exponential total-length lower bounds; their optimal relative succinctness remains open.

`tight up to a factor O(n)` は kernel product に限定する。より保守的な題名案：*Context versus Kernel Presentations of Context-Free Languages: Product-Measure Gaps and Observer-Dependent Total Length*。

### I09 — MINOR（L132–138,568–584）

product を正式な定義に入れる。total length は symbol-count cost であって bit length ではない。observer、type annotations、初期非終端集合を数えないことは本文に明記されているが、固定 alphabet・固定 observer での比較を前面に出すこと。通常の非終端名の符号化で対数 overhead が加わっても、多項式対指数の分離は維持される。任意に巨大な observer を無料にする比較とは区別する。

### I10 — MINOR（L282–286）

strictness は二元 indicator の存在主張であって、すべての indicator についてではない。また文脈側・核側は別々の witness と alphabet を使っている。`There exist two-element indicator typings ... witnessing strictness on each side, for every k≥1` とする。weak FCP の k=1 が未解決である点も明記する。

## S4 — 関連研究・書誌

L1989–2003 の新規3件の書誌を公開書誌・出版情報で照合した。3件とも正しい。

- Y. Filmus, *Lower bounds for context-free grammars*, Information Processing Letters 111(18), 895–898 (2011). <https://doi.org/10.1016/j.ipl.2011.06.006>
- M. Holzer and M. Kutrib, *Descriptional and computational complexity of finite automata—A survey*, Information and Computation 209(3), 456–470 (2011). <https://www.sciencedirect.com/science/article/pii/S0890540110001999>
- A. R. Meyer and M. J. Fischer, *Economy of description by automata, grammars, and formal systems*, SWAT 1971, 188–191. <https://doi.org/10.1109/SWAT.1971.11>

### I11 — OVERCLAIM（L315–317）

Filmus は CFG 自身のサイズの下界を扱う。本稿は文法と証人の joint cost を扱う。全ての文法の核語長を単独で押さえているわけではない。L852–855 の listing grammar では $\kappa=2n+1$ であり、指数的に長い核語を必須とする主張への反例になっている。

```diff
- Unlike the lower bounds of Filmus, ours bound not the grammar but
- the witnesses attached to it, and they hold for grammars of every size.
+ Unlike lower bounds on the size of a CFG itself, our bounds concern the
+ joint cost of a CFG and explicit witnesses. In fact, M_n has a linear-size
+ CFG. The lower bound on kernel length is conditional on the other grammar
+ parameters, while the product and total-length bounds hold for all
+ presentations.
```

### I12 — MISSING-REF（L108–112,289–317）

次の実在文献を比較対象に加えることを推奨する。書誌・要旨の確認を行ったが、全定理の比較・網羅的な新規性調査まではしていない。

1. W. Bucher, H. A. Maurer, D. Wotschke, *Concise description of finite languages*, TCS 14(3), 227–246 (1981). <https://www.sciencedirect.com/science/article/pii/030439758190044X> — 有限言語の production complexity の古典。最優先。
2. S. Hetzl, S. Wolfsteiner, *On the cover complexity of finite languages*, TCS 798, 109–125 (2019). <https://dblp1.uni-trier.de/rec/journals/tcs/HetzlW19.html> — exact generation と finite cover の相違。
3. M. Charikar, E. Lehman, D. Liu, R. Panigrahy, M. Prabhakaran, A. Sahai, A. Shelat, *The smallest grammar problem*, IEEE Transactions on Information Theory 51(7), 2554–2576 (2005). <https://doi.org/10.1109/TIT.2005.850116> — singleton language の圧縮。明示的な核語長と圧縮した核語の長さは異なる尺度。
4. K. Ellul, B. Krawetz, J. Shallit, M.-w. Wang, *Regular expressions: New results and open problems*, JALC 10(4), 407–437 (2005). <https://dblp.org/db/journals/jalc/jalc10.html> — Filmus の先行 permutation CFG 下界。
5. S. Wolfsteiner, *Grammatical complexity of finite languages*, PhD thesis, TU Wien (2020). <https://doi.org/10.34726/hss.2020.80501> — exact/cover/scattered complexity の文献入口。

CEH2010 の CBFG の kernel cardinality の下界は、本稿の CFG に付く証人の explicit length の trade-off と区別すること。`none bounds ...` は引用した研究に限定しても適用範囲を明確にし、世界初を断言しない。

## S5 — 移動による不整合

- $s_U$ の informal definition は導入 L196–202、厳密定義は L490。問題なし。
- $s\preceq h$ は L266–268 で先に定義済み、L444 の導入への参照は適切。
- Fact 2.3(b) の学習器への前方参照（L424–430 → L1222–1244）は明示的で論理循環ではない。
- §4 の冒頭は Theorem A の総長の証明が当該節にない現状と合わない（I01）。§5・§7・§8 の冒頭は内容と一致。§6 は既出の C(i)(ii) を回収して残りを証明する節。
- `frame/exemplar` の残存を全 TeX で確認したが、内部ラベル等を除き意図しない旧用語は見当たらない。

### I13 — MINOR（L250,258–263,1285–1292）

$\sim_s$-substitutability と $\mathcal C_s^{cf}$ が定義前に出る。表または Learning 段落より前に以下の短い説明を置く。

> Here, the fixed-typing class consists of context-free languages in which equally typed nonempty factors sharing a context have identical context sets (Section 7).

### I14 — MINOR（L141–147,626–630,946–948）

capture の informal explanation は、`R is the unique prefix y for which yT belongs to L' but yT° does not` と明確にする。§4 の冒頭は I01 の系を追加することで一致する。§6 の `some observer is necessary` は $M_n$ の polynomial total-length presentations の話に限定する。

### I15 — MINOR（L343–344,676,1025–1027）

alphabet を `finite nonempty alphabet` と明示し、空集合の最大値0という規約を Theorem general-lower でも参照。有限言語に対する空集合の二重閉包が空であることは非空 alphabet を用いる。

### I16 — MINOR（L480–486,750–752）

$G_n$ の補助 start $S_0$ にも強い FCP/FKP の証人が必要。同じ yield を持つ $E_n$ と同じ context $(\epsilon,\epsilon)$ と kernel $u_n$ を割り当てる旨を記す。容易に補えるため主要結果の誤りではない。

## S6 — 証明環境の機械照合

GitHubから新旧全文を取得し、JavaScript の正規表現で lemma/theorem/proposition/corollary/fact/definition/remark/openproblem/example/proof を抽出、ラベルで対応付けた。proof は直前 statement のラベルで対応付けた。導入の `mainthm` は別に集計した。

| 項目 | 結果 |
|---|---:|
| 旧版の対象環境 | 76 |
| 新版の対象環境 | 76 |
| 文字単位完全一致 | 60 |
| frame/exemplar の用語置換後一致（追加） | 10 |
| それ以外の既存環境差分 | 5 |
| 削除 | 1 |
| 新設 | 1 |
| proof環境（旧→新） | 31→31 |
| proof完全一致 | 30 |
| proof用語置換後一致 | 31 |
| mainthm環境（旧→新） | 3→4 |
| 宛先不明の ref/eqref/pageref | 0 |

既存環境の差分5件：`fact:ky`（旧444→新420）、`def:presentation`（582→568）、`prop:learners`（608→1246）、`rem:uniform-known`（1168→1449）、`op:reverse`（1659→1657）。削除 `ex:toy`、新設 `rem:Hn-total`。`op:reverse` の an→a を語の置換に伴う文法修正として許せば、71/76 一致という件数は再現できる。

ラベル削除は `ex:toy`, `sec:deletion`。追加は `sec:lower`, `sec:upper`, `rem:Hn-total`, `sec:total`。

### I17 — MINOR（L1449–1459）

組み替え記録は `rem:uniform-known` の `positive data alone (Section~\ref{sec:intro}).` → `positive data alone.` の変更を記載していない。差分の内訳を訂正する。数理内容の変更ではない。

**証明本文の一致という記録は支持される。** ただし、これは Lean の検証を再実行した結果ではなく、全定理の数学的正しさを証明するものではない。

## S7 — IJFCS との合致

### 公式組版規程

World Scientific の [IJFCS Instructions for Typesetting Manuscripts Using LaTeX](https://worldscientific.com/sda/1037/ws-ijfcs.pdf)（2025-01-16、7頁）を取得。p.1 と p.6 を紙面画像でも確認した。Abstract は200語未満で文献引用と独立数式なし、本文は10pt、版面幅5インチ。文献は第一著者のアルファベット順の番号式、付録は参考文献後。米国式綴り、8語以下の running head、ORCID 推奨。

### I18 — MINOR（投稿前必須、L75–97）

現 Abstract は空白分割251語（数式を各1 token として概算258語）で規定超過し、文献引用もある。短縮案：

> Context-free grammars in distributional learning can be equipped with finite sets of contexts or kernel words describing their nonterminals. We compare these presentations using a product measure of grammar parameters and witness length, and a total symbol-count measure including productions and witnesses. A capture condition for one-word deletions yields general lower bounds on the product size and total length of kernel presentations, even under finite-semigroup typings. For a family of uniformly deep binary-unary terms with at least one mark, untyped context presentations have polynomial product size, whereas all kernel presentations have exponential product size. Under a fixed two-element mark observer, context presentations also have polynomial total length, while kernel presentations remain exponential. Without an observer, both kinds have exponential total-length lower bounds, and their optimal relative succinctness remains open. We further establish opposite monotonicity properties under observer refinement and derive data lower bounds for specific distributional learners.

### I19 — MINOR（投稿前必須、L1–40,238–255,1731,1867–2005）

`ws-ijfcs` に移行し、番号引用・文献順・付録位置・theorem/equation numbering を調整。表の列幅合計15.3cmは新版面12.7cmを超えるため、表示尺度と学習量の二表に分けることを勧める。running head は `Context and Kernel Presentations`。American spelling に統一。著者の実際の ORCID のみを記入。誌面化したソースを再コンパイルする。

25頁は現在の article class での著者側の報告であり、IJFCS class の頁数ではない。公式ガイドには明示的な上限頁数は見当たらなかったが、submission guidelines の HTML を取得できなかったので上限なしとは断言しない。

### I20 — GAP（L319–326,1717–1729）

AI 使用を隠さない現在の申告は維持する。公式 [World Scientific position statement on authorship and AI tools](https://www.worldscientific.com/authors/position-statements/ai-tools) と [IJFCS submission guidelines](https://www.worldscientific.com/page/ijfcs/submission-guidelines) は取得不可。したがって実際の許容範囲は未確認である。同社別誌の[倫理規程](https://www.sciopen.com/journal/join_journal/publishing_ethics?id=1797898107187007489&issn=2301-3850)と[二次資料のまとめ](https://www.enago.cn/responsible-ai-movement/publisher-ai-guidelines/wsp-ai-guidelines)は責任・開示・データ共有を支持するが、IJFCS の直接規程を代替しない。

substantial proof drafting が許容されるか編集部・公式規程で確認すること。AI モデル・利用時期・役割、著者本人が検証した範囲を明記し、AI による独立レビューを人間による査読と同一視しない。Lean の commit 固定 URL に加え、README、Lean version、`lake build`、statement-to-theorem 対応表、新しい未形式化の主張を示す。公開 URL の匿名アクセスと build の成功は本査読では未検証。Funding、Competing interests、Data and code availability の記載は維持し、Funding は Acknowledgments に置くことも可能。

### 圧縮できる箇所

- L103–337 の導入：A/C を中心とし、B/D の重複した詳細を短い overview にする。
- L848–873：上界・総長の remark をまとめる。
- L896–942：exactly one mark の contrast は短くできるが証明は保存。
- L1222–1244：学習器定義は必要な条件を残しつつ簡潔化。
- L1431–1447：Algorithm 3 の補足は独立 remark または補遺へ。
- §8 の弱 FCP の反例の長い appendix は重要な証明なので削除しない。補足資料に移すなら査読者が閲覧できるようにする。

## S8 — 総合判定

**Major Revision（模擬査読としての判定。主要定理の反例を理由とするものではない）。**

| 観点 | 点数（100点換算） | 理由 |
|---|---:|---|
| 正しさ | 92 | A と算術は成立、旧 proof 環境一致。ただし独立コンパイル・Lean 未実施。 |
| 新規性 | 76 | 共同費用の下界と固定観測子下の分離。先行研究比較は拡充が必要。 |
| 重要性 | 72 | capture の一般原理と観測依存の分離。untyped total gap は未決。 |
| 書き方 | 68 | 結論、尺度の動機、Filmus、Lean、Abstract に修正点。 |
| IJFCSとの合致 | 87 | formal languages、descriptional complexity、学習理論に適合。誌面化と規程確認が必要。 |
| **総合** | **79** | 等重み平均。採択確率ではない。 |

### 全指摘一覧

| ID | 節 | main.tex行 | 分類 | 要旨 |
|---|---|---|---|---|
| I01 | S1 | 149–156;1036–1055 | GAP | 一般総長下界の独立系 |
| I02 | S1 | 680–682;1025–1027 | MINOR | 空語境界と非空核集合 |
| I03 | S2 | 238–252 | MINOR | 表の尺度・量化 |
| I04 | S2 | 861–872 | MINOR | 総長の厳密算術・最適値 |
| I05 | S3 | 132–138;1694–1695 | OVERCLAIM | 積サイズとデータ下界の論理方向 |
| I06 | S3 | 1686–1693 | OVERCLAIM | 一般削除の指数性・idealの仮定 |
| I07 | S3 | 95–97;319–326 | OVERCLAIM | Lean形式化の範囲 |
| I08 | S3 | 65–66;80–95 | OVERCLAIM | untyped総長分離の誤読 |
| I09 | S3 | 132–138;568–584 | MINOR | symbol countと除外費用 |
| I10 | S3 | 282–286 | MINOR | strictnessの量化 |
| I11 | S4 | 315–317 | OVERCLAIM | Filmusとの対比 |
| I12 | S4 | 108–112;289–317 | MISSING-REF | 有限言語の文法記述量研究 |
| I13 | S5 | 250;258–263;1285–1292 | MINOR | 学習クラスの定義前使用 |
| I14 | S5 | 141–147;626–630;946–948 | MINOR | capture説明と節冒頭 |
| I15 | S5 | 343–344;676;1025–1027 | MINOR | alphabetと空集合規約 |
| I16 | S5 | 480–486;750–752 | MINOR | 補助startの証人 |
| I17 | S6 | 1449–1459 | MINOR | 組み替え記録の差分漏れ |
| I18 | S7 | 75–97 | MINOR | Abstractの規程違反 |
| I19 | S7 | 1–40;238–255;1731;1867–2005 | MINOR | 公式組版未対応 |
| I20 | S7 | 319–326;1717–1729 | GAP | AI規程と再現性未確認 |

集計：FALSE 0、GAP 2、OVERCLAIM 5、MISSING-REF 1、MINOR 12、合計20件。今回の重点範囲での検出数であって、未検証箇所に誤りがないという主張ではない。

### 投稿前に必ず修正すべき10項目（優先順）

1. I01：一般総長下界を独立した系として証明し、Lean に追加。
2. I11：Filmus との対比を joint cost に限定。
3. I06：一般一語削除の指数性・ideal restriction の前提を明記。
4. I05：product measure と特定 learner の data lower bound の論理方向を修正。
5. I07：Lean の形式化済み範囲を正確にする（I17も修正）。
6. I08/I09：Abstractで untyped total-length gap が未決と明記、固定観測子・symbol count の位置づけを明瞭化。
7. I12：有限言語の文法記述量の先行研究を追加。
8. I18：Abstract を200語未満・引用なしに短縮。
9. I19：ws-ijfcs 化、表・文献・付録・番号の調整、コンパイル。
10. I20：AI の許容範囲を公式規程・編集部で確認し、再現性の情報を整備。

### 最終所見

論文の中心は Theorem A の一般 capture 原理と Theorem C(iii) の固定二元 observer による総長の指数分離とすべきである。Theorem B は learner-oriented parameter trade-off として位置づければ、生成規則を数えない尺度にも明確な動機が生まれる。大幅な証明の作り直しや untyped total-length 分離の解決を投稿条件にする必要はない。ただし本報告の指摘と正式投稿規程を反映する前に提出することは推奨しない。

## GitHub保存記録

各節終了直後、指定ディレクトリだけを変更した commit を作り、指定ブランチへの ref 更新成功を確認した。

| 節 | commit |
|---|---|
| S0 | `2b490656751acd32226152723d21e042a68a795b` |
| S1 | `1607d20f21eab5a668625db308adf9cb48eb802f` |
| S2 | `139065c5bccfc9e64c184367760a676df37df96a` |
| S3 | `0a0e5488e0c8f9ac63eec16fb30807d6b52adec8` |
| S4 | `45d787675ebe8a0cb8c63239bd91c47febff39a9` |
| S5 | `db4769a49bd005e641f2e586a4592fa9a3c20b1f` |
| S6 | `03aa5d6f9a4e452239e527740c15b60d83970e5e` |
| S7 | `ed91f97ca252f7962a3ad0c905a957032f72239f` |
| S8 | `78675ca6a0bb355e36e35a52cbdbe1f3f4e58291` |

`PROGRESS.md` は完了（制約付き）に更新。独立 pdfLaTeX・Lean の再実行、原稿PDF閲覧、公式AI/投稿規程HTMLの確認は残課題として明示した。
