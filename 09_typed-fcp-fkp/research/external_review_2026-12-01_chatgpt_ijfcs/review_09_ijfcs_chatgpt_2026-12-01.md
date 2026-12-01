# 論文 09 IJFCS 版 査読報告（ChatGPT、2026-12-01）

## 0. 対象と制約
- 読んだもの：`growupkuriyama-hub/Papers` の commit `c7410f02b77ea8b3cb873ffc07855635120439a0`、`09_typed-fcp-fkp/main.tex`（全1728行、blob `b8ca2b1c2ecfd39963cabd23597963376bd2cdf5`）、同 `main.pdf`（blob `6f503a013a1d66350acd9b66f0e94f8872d3560e`、PDFページツリーから28頁と確認）、`research/NUMBERING_2026-12-01.md`。PDFの圧縮オブジェクトと各頁のテキストを展開し、以下の頁番号を特定した。指定された版以外を原稿の代替としていない。
- 外部資料：Filmus (2011), *Lower bounds for context-free grammars*, IPL 111, 895–898, [刊行版](https://www.cs.umd.edu/~gasarch/TOPICS/desc/lowerbdsoncfg.pdf)（特にp.895の定義と導入）；World Scientific, [IJFCS LaTeX組版要領](https://worldscientific.com/sda/1037/ws-ijfcs.pdf)（2025年1月16日付）。AI方針については[二次資料によるWSP方針の紹介](https://www.enago.cn/responsible-ai-movement/publisher-ai-guidelines/wsp-ai-guidelines)と依頼書記載の方針を使用した。
- 確認できなかったこと：PDFの画像レンダリング（表の実際のはみ出し、行間、改頁位置の視覚確認）、World Scientificの現行AI方針の一次ページ、Leanの再ビルド・定理文と形式化の逐一照合、引用文献の全件照合、旧稿からの全差分。したがって以下は指定版TeXの独立した数学的読解とPDFの頁対応を中心とした投稿前査読であり、組版・形式検証の完了証明ではない。点数は本査読独自の等配点であり、実際のIJFCS編集部の判定ではない。

## 1. Corollary 4.4

**判定：成立。**（pp.11–12、TeX 725–749行。）新しい系に関して、反例も本質的な証明の穴も見つからなかった。

型付きの場合、Lemma 3.5（p.10、619–643行）は、型付きSPPの存在を、同一の生成規則と同一の核集合をもつ型なしSPPへ移す。Def. 3.4は型と観測子を費用に数えないので、ここで総長は不変である。型付き文法を再構成したり核を追加したりする必要はなく、帰着は正しい。

$R=\lambda$ の場合、右辺は0で自明。$T=\lambda$、$R\ne\lambda$ の場合、根のyieldそのものが捕捉されるため $R\in K_S$ であり、総長は少なくとも $|R|+1$。$(\sqrt{|R|}-1)^2\ge0$ から所望の下界が成立する。

$R,T\ne\lambda$ の場合の要点を次のように独立に確認した。

1. 最小節点数の導出木で同一非終端記号が祖先・子孫に出現したとする。間にある側方yieldが非空なら反復で異なる長さの語が無限個得られ、有限性に矛盾する。すべて空なら下側の部分木で上側を置き換えられ、最小性に矛盾する。
2. 切断位置の左右にまたがる鎖節点を $v_1,\ldots,v_m$ とし、その使用規則を $A_i\to\alpha_i$ とする。左辺が相異なるので規則も相異なり、$q=\sum_{i=1}^m|\alpha_i|$ は重複計上を含まない。
3. $R$ の任意の文字位置について、その位置を含む最深の鎖節点を選ぶ。その右辺で当該位置を生む記号は、直接の終端記号か、切断の左側だけにyieldをもつ非終端記号の子である。後者が切断を横断していたなら最深性に反する。各右辺の**記号の出現位置**は高々一つのこの種の区間を生む。空yieldは0文字しか被覆しない。
4. 前者の区間長は1、後者はLemma 4.1によって対応する核集合に属するので高々 $\kappa$。したがって実際に $|R|\le\sum_i |\alpha_i|\max(\kappa,1)=q\max(\kappa,1)$ が成立する。Theorem 4.3の $\rho|N|$ を上から使う粗い計数ではなく、同じ被覆を実際の規則長の総和で数え直している。
5. すべての核集合が空だと仮定すると、$\emptyset^{\rhd\lhd}=\emptyset$。実際、任意の $x$ について十分長い左文脈 $u$ を選べば $ux\notin L'$ となり、$x\notin\emptyset^{\rhd\lhd}$ である。有限性と非空アルファベットの前提がここで効く。一方SPPの初期成分の和集合は非空の $L'\ni RT$ である。矛盾。従って最長の核語が実在し、$\kappa=0$ でも空語の記録費用1がある。
6. 規則の費用と核語の費用はDef. 3.4の別の加算項なので、総長 $\Lambda\ge q+\max(\kappa,1)\ge2\sqrt{|R|}$。

最後の「Prop. 6.3とTheorem 6.4の総長の下界はこの系の例」という記述も正しい。ただしその二つに旧来の同じ証明が残っているため、新設したCorollary 4.4を直接引用するよう整理すべきである（C01, MINOR, pp.17–18, 1070–1083・1103–1111行）。これによりTheorem 6.4の $R=\lambda$ 等の境界条件を再処理する必要もなくなる。Corollary 4.4を本文から削る理由はない。

## 2. 主定理と本文の対応

Theorem A（p.2）はLemma 4.2、Theorem 4.3、Corollary 4.4から成立する。$T\ne T^\circ$ と右消去により $RT$ は削除されず、捕捉条件が得られる。型付きの積下界についてはLemma 3.5およびその直後の帰結（p.10）も論理的に使用しているので、Theorem Aの括弧内の参照に明記するのが望ましい（C02, MINOR, 159–166行）。

Theorem B（p.3）の各項は、(i) Prop. 5.2（p.14）、(ii) Theorem 4.5（p.12）、(iii) Prop. 5.1(c)（pp.13–14）と一致する。$F_n$ の開始規則は $\sum_{d=0}^{n-1}2^d=2^n-1$ 個、その他は $1+2(n-1)$ 個で、合計 $2^n+2n-2$。最大右辺長は $3n$。$H_n$ の非終端記号数 $2n$、右辺長上限4、核の最大長も一致する。

Theorem C（p.3）の(i)はProp. 5.1(b), 5.2、(ii)はTheorem 4.5, Remark 5.4、(iii)はProp. 6.3（またはCor. 4.4）、(iv)はTheorem 6.7（pp.18–19）の $j=1$ の場合に一致する。本文の下界 $2^{n/2}$ は $(\ell+1)\sum|\alpha|\ge2^{n-2}$ から相加相乗平均で正しく得られる。

**Remark 5.3の算術（p.15、912–928行）：正しい。** 規則を独立に数えると、$(E_0,1)$ は1規則で費用2、$(E_1,\zeta)$ は1規則で費用4、その他の非マーク型 $n-1$ 個は各5、その他のマーク型 $n-1$ 個は各 $3(4+1)+2(3+1)=23$。従って規則費用は $2+4+(5+23)(n-1)=28n-22$。核語は以下の通り。

- 非マーク側：$\sum_{i=0}^{n-1}(3\cdot2^i-1)=3\cdot2^n-3-n$。
- マーク側：$\sum_{i=1}^n(2i+2)=n^2+3n$。
- 合計：$3\cdot2^n+n^2+2n-3$。規則を加えて $3\cdot2^n+n^2+30n-25$。

$n=2$ では8規則、4核語、規則費用34、核費用17、総長51となり、閉形式とも一致する。

Table 1（p.4、244–259行）のデータ欄を確認した。$L_n$ の型なし文脈・型なし核の $O(n^2)$、$s_U$ 文脈の $O(n^2)$、$s_U$ 核の $\kappa\ge3\cdot2^n-2$ は正しい。$M_n$ の型なし文脈の積 $O(n^3)$、総長下界および $F_n$ の総長 $\Theta(n2^n)$、型付き文脈総長 $O(n^2)$、核の両下界と $H_n$ の上界・正確な総長も正しい。ただしキャプション末尾の無限定な $L_n$ に対する $O(n^2)$ は、表の最下段と矛盾する読み方を許す（C03, OVERCLAIM）。この上界を全観測子・全提示に適用する読み方はRemark 5.4によって明示的に否定される。

Table 2（p.4、262–275行）のRec、primal、dual各下界はそれぞれCor. 7.3、Cor. 7.5、Prop. 7.6の記載と一致する。primalについては型付き版も対象だが、表にそのことが明記されていない（C04, MINOR）。またRecの欄にのみ $L_n$ の比較を含むことはキャプションとわずかにずれる。式の誤りではない。

## 3. 言い過ぎの点検

題名の “Succinctness Gaps” は、積尺度では型なしの指数分離、総長では固定 $s_U$ の下での指数分離があるので維持してよい。型なし総長の指数分離を証明しているという意味に取らせないため、Abstractだけでなく結論にも未解決性を1文で明記すべきである。結論冒頭は尺度と観測子を指定しないまま指数差を宣言しているが、後続文脈では限定があるため、数学的な誤りではなく解釈上の問題である（C05, MINOR, pp.25–26, 1593–1619行）。

Abstract（p.1）、Theorem A（p.2）、結論（p.25）は一般の捕捉条件に対して指数下界を主張していない。結論は明確に $|R|$ の線形下界・平方根下界を示し、$|R|$ がパラメータ $n$ に対して指数的な族に限って指数下界へ移行している。ただし「指数的」の基準が語の長さではなく、族の添字（ここでは一様深度 $n$、小さいCFGの記述規模に比例する量）であることをAbstractにも明記する方がよい（C05）。

積尺度の動機（p.2、134–149行）の論理方向は正しい。具体的な学習器の出力提示の積がデータ長 $d$ の多項式 $p(d)$ 以下であり、対象の全核提示の積が $b(n)$ 以上なら $p(d)\ge b(n)$。従って $b(n)$ が指数的で $p$ の次数が固定なら $d$ も指数的となる。規則数が小さいとは結論しないし、別の学習器に対する下界にもならない。結論の “The product size bounds the data” は方向が曖昧で、下界の伝播を明記した表現に直すのがよい（C06, MINOR, p.25, 1604–1606行）。なおAbstractの積尺度の説明に $\max(\ell,1)$、$\max(\kappa,1)$ の切り上げがないのは軽微だが、定義と揃えるべきである（C05）。

Filmus (2011) の対比（pp.1,5、108–112・329–334行）は正しい。原著は規則ごとに $|\alpha|+2$ を加えたCFG自体のサイズについて、特定の有限言語族に下界を与える。論文09の規則費用 $|\alpha|+1$ との違いは定数因子であり、本質は規則のみに制約するのか、規則と明示的証人を合わせた提示に制約するのかである。論文09では $M_n$ 自体に線形規模のCFGが存在するので、Filmus型の通常CFGサイズ下界と同一視していない。先行研究対比をさらに明確にするなら、原著の定義と本稿の相違を1文だけ補えば十分である。独立した欠落文献は今回確認できなかった。

Prop. 8.1（pp.24–25、1512–1553行）の包含方向は正しい。(b) は細かい型で同質な核が粗い型でも同質であることとLemma 3.5による帰着、(c) は型の積構成とSPPのファイバーへの制限を使用する。strong FCPについてはyieldそのものの制限となる。弱FKPとvery weak FKPの一致も、核語を規則として追加しても型が保たれるため正しい。

ただしAbstract・導入・結論で繰り返す “enlarges” / “shrinks” は真包含を連想させる。現版に残した命題は非厳密包含であり、$s=h$ は当然ながら等号の例である。弱FCPには結論を与えていないことも1箇所で明言するべきである（C07, OVERCLAIM, pp.1,5,24–25, 95–97・295–304・1512–1519・1606–1608行）。なお真包含を示す旧命題を復活させる必要はない。

## 4. 削除の後始末

指定TeXを通読し、削除された主定理D、厳密包含の命題、弱FCPの非単調性の命題、削除した付録と未解決問題への明示的な参照は認めなかった。番号対応表も、現版の命題・補題の順序と一致する。旧版の全履歴を比較したわけではないので、差分としての完全性は未確認。

言語学的枠組みはおおむね除去されている。なおHyman (2006) が、導入のobligatorinessと結論のculminativityに残る。これは仮定の数学的根拠ではなく、例の動機であることが本文で限定されているので、誤りではない。しかしIJFCS向けに焦点を合わせるなら、その説明をProp. 5.5の前の短い1文だけにまとめるか削るのが自然である（C08, MINOR, pp.2–3,15–16,26, 174–176・950・1610–1616行）。TeX内部の `prop:untyped-frames`、`thm:frame-total`、`op:frame-exponent` などは旧命名だがPDFの主張ではなく、改名のための大規模修正は不要。

関連研究から主定理Dを外した後も流れは破綻していない。§8の包含関係は独立の結果として残す理由があるが、導入で詳しく予告した直後に関連研究でも同じ位置づけを説明しているため、現版では少々反復的である（C09, MINOR, p.5, 286–318行）。

## 5. IJFCS への適合

28頁という長さだけを理由に不適合とは判定しない。公式組版要領からはAbstractの条件と文字領域を確認できたが、現行の投稿システムでの頁数制限は未確認。数学的には§4の捕捉、§5の構成、§6の総長分離が論文の中心であり、残りは結果の位置づけに役立つ。

最も安全に圧縮できる箇所はProp. 6.3とTheorem 6.4の重複証明（C01）。続いて導入の定理A–C、表1–2、各定理直後の叙述には反復がある。表1は重要だが表2は学習節に移してもよい。§7末尾のKanazawa Algorithm 3に関する長い非番号付き段落（pp.23–24、1486–1502行）は、主結果より引用先のアルゴリズムへの細かい依存が大きい。今回このアルゴリズムの全仮定を独立に照合していないので誤りとは判定しないが、独立した命題と証明にするか、短い関連研究の記述まで圧縮する選択を推奨する（C09）。

Abstractは空白区切りで198語（ハイフン付き語を1語、Lean 4を2語として計数）。引用コマンドと別行数式はない。この数え方では公式要領の200語未満を満たすが、ハイフンの扱い次第で超過し得る余裕のない長さである。C05の修正と同時に170語程度を目安に短縮すべきである（C10, MINOR, p.1, 81–99行）。

表の横幅について、TeX上のTable 1の固定幅列の合計は12.3cm、Table 2も12.3cm。外側の余白を `@{}` で除いても、Table 1には内部の列間隔が4個残る。標準の `\tabcolsep=6pt` なら合計約13.14cmとなり、公式要領の本文幅5インチ（12.7cm）を超える。クラス内部の実効値と実際のはみ出しは未確認であり、断定はしない。投稿PDFで確認し、必要なら局所的に列間隔を狭めるか列幅を調整すること（C11, MINOR, p.4, 244–275行）。

定理の節番号式および主定理A–Cの独立番号に不整合は認めない。文献は25件、番号式であり、実際のPDFテキストでも番号が出力されている。著者名順を基本とする組版要領と概ね一致するが、Clarkの単著の年順は2010、2011、2015、2016となっており、全刊行情報を再検証したわけではない。arXiv v5を明記した自己引用は査読中原稿と刊行済み論文を混同していない。

Statements and Declarations（p.26、1621–1648行）は資金、利益相反、データ・コード、AI使用を含み、形式的には不足が見当たらない。ただしAI使用の “among others” は、ツールの特定を求める方針と照らして曖昧である。実質的に利用したその他のツールがあるなら名称を追記すること。推測でモデル名を記載してはならない。さらにLeanによる検証の例外は本文で明示済みなので、申告欄でもすべてを形式検証したという読み方を避けるべきである（C12, MINOR, p.26, 1642–1648行）。出版社の一次方針を取得できなかったため、方針適合の最終確定は未確認。数学的証明作成へのAI利用を隠すような修正は不適切である。

## 6. 総合判定
- 判定：**Minor Revision（投稿前の軽微修正）**。
- 点数：**86/100**。

今回の重点だったCorollary 4.4に本質的な欠陥は認められず、Remark 5.3の計算も正しい。主定理の記載と本文の整合も保たれている。今回の指摘で主定理自体の撤回や再証明を必須とするものはない。ただしTable 1のキャプションの無限定の上界、非厳密包含の表現、AI使用申告の曖昧さは投稿前に解消すべきである。型なし総長に関する真の最適値の隔たりはなお未解決であり、これが理論上の限界である。積尺度は学習器への応用に合理性がある一方、規則数を無視するので記述長の分離とは別の結果として評価した。採点はこの制約と、形式化・全引用の独立再検証を完了していない点を反映する。

| 観点 | 点数 | 理由 |
|---|---:|---|
| 正しさ | 19/20 | 新規系、境界条件、算術、主定理の対応を確認。旧結果全件の再証明・Lean検証は未実施。 |
| 新規性 | 17/20 | CFG自体でなく証人を含む提示に対する捕捉下界と固定観測子下の総長分離。ただし先行性の網羅的調査は未完了。 |
| 重要性 | 16/20 | 具体的学習器への下界と一般捕捉原理は意味があるが、型なし総長最適値の分離は未決着。 |
| 書き方 | 17/20 | 重複証明、尺度・包含の限定、表のキャプションに改善余地。 |
| IJFCS との合致 | 17/20 | 記述複雑性との適合は良好。組版の視覚確認とAI方針一次資料の照合は未完了。 |
| **総合** | **86/100** | Minor Revision。 |

## 7. 指摘一覧

| ID | 分類 | 場所（番号・頁・行） | 要旨 | 修正案 |
|---|---|---|---|---|
| C01 | MINOR | Prop. 6.3, Theorem 6.4, pp.17–18; 1070–1083, 1103–1111 | Cor. 4.4を新設したのに旧証明を反復している。 | Prop. 6.3後半を “The lower bound follows from Lemma 4.2 and Corollary 4.4.” に変更。Theorem 6.4後半を “The lower bounds follow from Lemma 4.2, Theorem 4.3 and Corollary 4.4, using Lemma 3.5 for typed kernel presentations.” に変更。 |
| C02 | MINOR | Theorem A, p.2; 159–166 | 型付き積下界への帰着の参照を明記。 | “kernel lower bounds; Lemmas 3.5 and 4.2, Theorem 4.3 and Corollary 4.4” |
| C03 | OVERCLAIM | Table 1, p.4; 244–250 | キャプションの無限定な $L_n$ の多項式上界は、$s_U$ 核の指数下界と衝突する読み方になる。 | “For the untyped context and kernel presentations of $L_n$, and for its $s_U$-typed context presentation, the stated constructions have size $O(n^2)$ in both measures.” |
| C04 | MINOR | Table 2, p.4; 262–275 | primal下界の型付き版適用が表で明示されない。Rec行だけ $L_n$ も扱う。 | “Data lower bounds for specific learners on $M_n$, with a comparison for $L_n$.” および “$\mathrm{Primal}_{r,k}$, untyped or typed under any fixed observer, at convergence”. |
| C05 | MINOR | Abstract, p.1; 81–99; Conclusion, pp.25–26; 1593–1619 | 指数分離の尺度・観測子・パラメータを結論冒頭でも固定する。Abstractの積尺度の記述も正確にする。 | “Context and kernel presentations can differ exponentially in product size without an observer and in total length under a fixed mark observer. Whether their optimal untyped total lengths for $M_n$ differ by more than a polynomial factor remains open.” Abstract案はC10。 |
| C06 | MINOR | Conclusion, p.25; 1604–1606 | “bounds the data” は上下の方向が曖昧。 | “The lower bound on kernel product size yields data lower bounds for $\mathsf{Rec}_s$ and the primal learner with fixed parameters.” |
| C07 | OVERCLAIM | Abstract, p.1; Introduction, p.5; Prop. 8.1, pp.24–25; Conclusion, p.25; 95–97, 295–304, 1512–1519, 1606–1608 | 非厳密包含だけを残したため、真包含を連想させる語を修正する。弱FCPを包含主張に含めない。 | “Under refinement, the typed very weak and strong context classes are nondecreasing, whereas the typed very weak kernel classes are nonincreasing (with respect to inclusion). No monotonicity claim is made here for the weak FCP.” |
| C08 | MINOR | Introduction, pp.2–3; Prop. 5.5, pp.15–16; Conclusion, p.26; 174–176, 950, 1610–1616 | 言語学的動機が分散。数学的結果には不要。 | Hymanに関する二つの説明をまとめるなら “We also consider the exactly-one-mark variant, inspired by culminativity in word prosody.” をProp. 5.5の前に置く。 |
| C09 | MINOR | Introduction, p.5; §7, pp.23–24; 286–318, 1486–1502 | 主結果と周辺結果の密度に差がある。Algorithm 3の非番号付き長段落は引用先の独立確認が必要。 | 圧縮する場合は “The refutation argument also applies to related context-based learners under suitable restrictions; we leave a detailed comparison outside the scope of this paper.” とし、証明しない一般化を断定したくなければこの文も削除する。厳密な主張を維持するなら条件と証明を明示する。 |
| C10 | MINOR | Abstract, p.1; 81–99 | 空白区切り198語で余裕がない。 | 下記の短縮案。 |
| C11 | MINOR | Tables 1–2, p.4; 244–275 | 固定列幅と列間隔の合計が本文幅を超え得る（実際の視覚確認は未実施）。 | Table 1を例えば `\setlength{\tabcolsep}{2pt}` で局所調整し、実際の `\textwidth` と照合。英文キャプションはC03を使用。 |
| C12 | MINOR | Use of AI tools, p.26; 1642–1648 | “among others” が不特定。形式検証済み部分とその他の検証を区別する。 | “Generative AI tools, including Anthropic's Claude and OpenAI's ChatGPT, were used to assist in developing and revising proofs, drafting text, writing computational scripts, and developing the Lean 4 formalization. The author reviewed the outputs and takes full responsibility for the accuracy, originality and integrity of the article. The scope and exceptions of formal verification are stated in Section 1.” 実際に使ったその他のツールは著者が確認して列挙すること。 |

C10のAbstract置換案（約166語、引用・別行数式なし。Leanに関する記載は著者による現状申告を前提とする）：

> We compare context-free grammar presentations with finite context or kernel witnesses using two measures: a product of the number of nonterminals, maximum production length and maximum witness length (with witness length at least one for this measure), and total symbol count. A capture condition for one-word deletions from finite languages yields general lower bounds on both measures for kernel presentations, including those typed by finite-semigroup observers. For a family of marked binary-unary terms, untyped context presentations have polynomial product size in the common constructor depth, while kernel presentations require exponential product size. Under a fixed two-element mark observer, context presentations have polynomial total length, whereas kernel presentations require exponential total length. Untyped presentations of both kinds require exponential total length; whether their optima differ by more than a polynomial factor remains open. We establish non-strict inclusions between typed presentation classes under observer refinement and derive data lower bounds for specific learners. All numbered results except one cited fact and two new statements are formalized in Lean 4.

分類集計：FALSE 0件、GAP 0件、OVERCLAIM 2件、MISSING-REF 0件、MINOR 10件。FALSE 0件は今回の検証範囲内で反例を発見しなかったという意味であり、全定理の正しさを保証するものではない。C03はキャプションのスコープ、C07は非厳密包含の言い方に対する指摘であり、いずれも証明された定理そのものへの反例ではない。

## 8. 投稿前に必ず直すべきもの（重要な順、最大 10 件）
1. C03：Table 1のキャプションで $O(n^2)$ が適用される場合を限定し、$s_U$ の核下界と衝突させない。
2. C07：Abstract・導入・結論で非厳密包含であることを明示する。弱FCPを主張対象から明示的に外す。
3. C05, C10：Abstractを短縮し、指数分離の尺度と族のパラメータを明示。結論でも型なし総長の最適値比較は未解決と明記する。
4. C12：AI使用ツールを実態に即して開示し、形式検証の範囲と例外を明瞭にする。World Scientificの最新の一次方針に著者自身が照合する。
5. C11：最終PDFを再コンパイルし、特にp.4の表の横幅と参照・改頁を視覚的に確認する。今回は画像レンダリングによる確認ができなかった。

C01、C02、C04、C06、C08、C09は修正を推奨するが、単独では投稿を妨げる重大な欠陥ではない。
