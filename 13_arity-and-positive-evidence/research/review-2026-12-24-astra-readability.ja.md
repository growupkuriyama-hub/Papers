# 論文13の改稿提案　TCS #1 の査読者が立ち止まる箇所

**2026年12月24日｜Typings, Holes and the Length of Positive Evidence｜英語版 2149356**

[対象の英語版](https://github.com/growupkuriyama-hub/Papers/blob/21493563fb262397cca7ecbac4a3465841e32936/13_arity-and-positive-evidence/main.pdf) ／ [TeX 一式](https://github.com/growupkuriyama-hub/Papers/tree/21493563fb262397cca7ecbac4a3465841e32936/13_arity-and-positive-evidence) ／ [TCS #1 査読原文](https://mail.google.com/mail/u/?authuser=growup.kuriyama%40gmail.com#all/1a0912634c8f09e3) ／ [査読回答の項目番号](https://github.com/growupkuriyama-hub/Papers/blob/21493563fb262397cca7ecbac4a3465841e32936/01_fixed-h-cfg/response/response_round1.tex) ／ [10月22日の改訂版記録](https://github.com/growupkuriyama-hub/Papers/tree/21493563fb262397cca7ecbac4a3465841e32936/01_fixed-h-cfg/archive/tcs-r1-2026-10-22)

頁・節・行はこの版で固定した。R1.1–37、R2.1–11、E.1 は TCS #1 の査読原文に対応する著者回答の整理番号。以下の評価、英文、追加例は今回の提案であり、論文13に対する実際の査読結果ではない。欄外注釈の A は優先改稿、B は説明の改善、C は任意の整理を示す。同じ問題に複数の頁から触れている。

## まず直す五か所

| 順位 | 現在の頁 | 読者の疑問 | 最小の修正 | TCS #1 の対応箇所 |
|---|---|---|---|---|
| 1 | 9–12 | 学習器は目標文法や短い代表をどう入手するのか | (S)(L)(D) を先に置き、証人を選ぶ側を明示。終端規則を一つ追う | E.1、R1.18、R2.2、R2.8 |
| 2 | 2、12 | 型付けの変更で何が変わるのか。言語の違いを見ているだけではないか | 同じ $W_n$ の上で二通りの費用を比較する | R1.3、R2.1、R2.3 |
| 3 | 1、8、10、14–15、29 | 小さい標本を読み終えればその時点で文法が固定されるのか | 標本・選んだ列・任意のテキストを分け、表1と系7.6の主語を直す | R1.7、R1.24–25 |
| 4 | 19–26 | 何を保存して、何は変えてよいのか | 補題5.4、6.4、6.6に各一つの中間式を加える | R1.23、R1.27、R2.2 |
| 5 | 4、6、13、18、29 | この定義や補題は後でどこに使うのか | 補題2.2を文章化。補題3.7の $\mathcal Z$ を外す。正規化と応用を後置 | R1.22、R1.26、R1.34、R2.4、R2.6、R2.11 |

**判断。** 全体の章順と二本の主定理は維持する。読者の負担は、第3節で実行対象と証明用の対象を往復すること、第6節で局所的な構成の目的を後から知ることに集中している。まず上位三項、その後に証明の接続を直す。TCS #1 の旧稿に対する大幅圧縮の要望を、この原稿の頁数目標にはしない。

## 1　査読者が何を問題にしたか

| 原文・回答の趣旨 | 論文13での診断 |
|---|---|
| 編集者 E.1 は特に学習部分について、説明の曖昧さが正しさの確認にも響くと指摘 | 「学習できる」の意味を要旨から系7.6まで揃える。式(1)の例と補題3.9のトリガーは削らない。 |
| R1.2、R1.4–5、R1.8–9、R1.15–17 は未定義語、用語の過剰、記号の不統一、細分化を問題視 | 定義集を増やすより、使わない略記を消す。冒頭の四つの証拠概念は、二つに絞ってから後で展開する。 |
| R1.18、R1.21、R1.26–29 はアルゴリズム、導入目的、数学的性質の順を重視 | 目標を知らない読者が第3節の最初だけで仮説を構成できるようにする。その後に「どの正例を見せれば十分か」を証明する。 |
| R1.7、R1.24–25 は再計算の継続と文法そのものの収束を区別 | 現在の補題3.9は既にこの点を解決している。誤読を招くのは表1と節をまたぐ要約の方。 |
| R2.1、R2.3 は型付けを先に知る意義と、結果が届く具体的な対象を要求 | 同じ言語・同じ文法で型付けを変える例と、同じ型付けで穴数を変える例を対にする。 |
| R2.2、R2.6、R2.8 は各情報を証明が本当に使うか、終端規則ごとの証人を確保したかを点検 | $\mathcal Z$ は外せる。逆に式(1)の規則ごとの例、補題6.6の $\Phi_i$、第7節の二重タグは必要性を実演する。 |

前回点検後の [#928](https://github.com/growupkuriyama-hub/Papers/pull/928) で、定理2.11の多項式の一様性、系4.7の空語情報、系7.5の過渡型への限定は反映済み。以下では再修正を要求しない。

## 2　導入に一つだけ例を足すなら

### 同じ括弧言語の証拠量が、文字への割当てだけで変わる

§1.1 の $D_n$ は「非終端記号が自分で導けない語でも代表になる」という原理を伝える。続く $W_n$ は本当に長い語が必要な場合を示す。ただし二例の間でアルファベット、文法、言語がすべて変わる。**$W_n$ をそのまま使い、括弧二文字の割当てだけを変える**と、R2.1への答えがさらに明確になる。

$U(x)=\lceil x\rceil$、$P(x,y)=\lfloor xy\rfloor$、$u_i=U^i(a)$ とする。両方とも $\bar d=f=1$、同じ階数二の文法、同じ値域 $U_1=\{1,\zeta\}$ を用いる。$W_n$ 自体は補題7.1により、どちらの型付けでも一穴の条件を満たす。

| 比較 | 現行の $s_{\mathrm U}$ | 追加する $t$ |
|---|---|---|
| 型 $1$ の文字 | $a,\lfloor,\rfloor$ | $a$ |
| 型 $\zeta$ の文字 | $\lceil,\rceil$ | 四括弧すべて |
| レベル $i\ge1$ の実現型 | $1,\zeta$ | $\zeta$ のみ |
| $W_n\setminus\{w_n^*\}$、$n\ge2$ | 一穴の条件を満たす | 一穴の条件を破る |
| $W_n$ の特性標本 | クラスで成功するどの演算子にも長さ $3\cdot 2^n-2$ の語が必要 | $\mathcal B^{\le2}_{1,t}$ に $n+1$ 語、費用 $3n^2+4n+2$ の標本がある |

**上界の証明。** レベル $i$ の名前を $u_i$、外側文脈を $U^{n-i}(\square)$ とする。名前の例、葉と単項規則の例はすべて $u_n$ に一致する。二分規則の例を加えると命題3.2の式(1)がちょうど

$$
F_n=\{u_n\}\cup\{U^{n-i}(P(u_{i-1},u_{i-1})):1\le i\le n\}
$$

となる。二分岐が現れる深さで語は互いに異なる。語長は $2n+1$ と $2n+2i$。定義2.8(f) の単位費用込みで

$$
\|F_n\|=2n+2+\sum_{i=1}^n(2n+2i+1)=3n^2+4n+2.
$$

これは構成した標本の正確な費用であり、最小費用の主張はしていない。$n=2$ なら標本は $\{\lceil\lceil a\rceil\rceil,\lceil\lfloor aa\rfloor\rceil,\lfloor\lceil a\rceil\lceil a\rceil\rfloor\}$。費用は22。全二分岐語は入らない。

**下界の対照。** $n\ge2$ として $x=w_{n-1}^*$、$y=u_{n-1}$ と置く。小さい言語では $P(x,y),P(y,y),P(y,x)$ は受理され、$P(x,x)$ だけが除外される。$t$ では $x,y$ は同型であり、$P(\square,y)$ を共有するのに $P(\square,x)$ で区別される。$s_{\mathrm U}$ では両者の型が違う。この一行で、型の変更が学習器に課す識別義務を変える仕組みが見える。

**使い方。** §1.1 最終段落を短い比較に差し替え、検算を命題3.4の直後へ置く。別添の TeX はこの二か所に分割済み。$D_n$ の再説明は p.8 に残し、p.12 の再掲を削れる。新しい定理番号は要らない。

### 同じ型付けで穴の数を変える場合

例4.8の $s_{\rm set}$ を使う。$\{a,b\}$ の繊維に $ab,ba$ があり、$f=1$ を固定しても一穴でクラス全体の下界、二穴まで要求すると上界が出る。その後に $f=2$ として、交差言語まで含むことを説明する。交差言語自体が一穴で指数下界を達成すると書いてはいけない。

> Keep the letter-set typing of Example 4.8 fixed. Even for CFGs, the one-hole class requires exponential evidence in the worst case, whereas its subclass satisfying both the one- and two-hole conditions admits polynomial evidence. With fan-out two, the latter promise still admits the non-context-free language of Example 4.8.

## 3　読者が第3節を一方向に読める構成

| 改稿後の順 | 元の材料 | 読み終えて答えられる問い |
|---|---|---|
| §3.1 正例からの文法構成 | pp.11–12 の (S)(L)(D)、健全性、計算量の要点 | $K$ のどこを見て規則を足すか |
| §3.2 代表と証人 | pp.10–11 の保存性、式(1)、命題3.2、系3.3、命題3.4の個数評価 | 未知の $G$ の全導出を覆う標本はなぜ短いか |
| §3.3 階数の上限を外す | 二分化と拡張データを二つの段落に分ける | 一穴と複数穴で異なる制約は何か |
| §3.4 識別とロック | §3.5 の順序の例、補題3.9、十分性の証明 | いつ文法自体が安定するか |

多ソート表示を残す場合でも、「以下の一般論で $q$ は具体的にはタプルの成分数、演算は良いテンプレート、文脈は定義2.1」と最初に置く。より短くする場合はタプルで一度だけ証明し、語の場合をその制限として扱う。一般化を削る際は [12] の先行性と [13] との関係を残す。

### §3 の冒頭案

> The operator sees only the sample and the fixed parameters. It creates one nonterminal for each observed tuple and links two such names when their types agree and the data exhibit a common context. We first show what these rules can generate. We then fix a target presentation solely to choose a sample that lets the hypothesis simulate every target derivation.

### 命題3.2で証明まで持ち越さない仮定

現状は一般の署名に移った直後に $G,L,r_G$、サイズ、許された言語の範囲を読者が補う。命題の冒頭で量化し、後で使う健全性を結論にも出す。二段の記述でよい。

> Let $G$ be a grammar over the signature just described, of rank $r_G$, generating $L$ at the example sort. Assume that $L$ satisfies the common-context condition. For every language $L'$ satisfying the same condition and every finite $K\subseteq L'$, a hypothesis built by the tests of Definition 3.1 generates only examples in $L'$.
>
> For the converse inclusion, choose the following witnesses from $L$. If the operator includes the indicated starts and tests whenever the witnesses are present, their set is characteristic for $L$.

一般の署名でサイズを残すなら各ソートのサイズ関数を明示し、選んだ文脈と使う演算の増加量だけに上界を課す。全ての可能な文脈に共通の定数を要求すると、任意長の外側文字列を持つ応用と合わない。

### R2.8 に直接答える終端規則の例

> Consider $S\to cA$ and $A\to a\mid b$ with the trivial typing. Choose $a$ as the name for $A$. The name witness is $ca$, while the rule $A\to b$ contributes $cb$. The common context $c\square$ licenses a link from the name of $a$ to that of $b$, followed by the nullary rule emitting $b$. For $A\to a$ the nullary rule alone suffices.

これは名前から両規則を再現できることの確認である。現行の式(1)は既に両方を含む。p.11 の “A rule passing the test … is a link (L) followed by …” は $x=z$ の場合にもリンクが要るように読めるので、次に差し替える。

> If $x=z$, the decomposition (D) alone implements the test. Otherwise use the link (L) from $x$ to $z$ followed by (D) at $z$.

### 表1の改稿案

| 正例からの構成 | 多項式費用を示す範囲 | 標本の語数 | 補題3.9による逐次更新 |
|---|---|---|---|
| $\mathcal B^{\le c}_{f,s}$ | 階数上限 $c$ を固定し、$\bar d\ge2$ または $\mathrm F_s$ | $O(\lvert G\rvert)$ | 多項式時間 |
| $\mathsf{Rec}_s$ | $\bar d=1$、$\mathrm F_s$、任意階数の CFG | $O_s(\lvert G\rvert)$ | 多項式時間 |
| 拡張データに対する $\mathcal B_{f,s}$ | $\bar d\ge2$、任意階数 | 多項式個 | 計算可能。現構成では指数時間になり得る |

> Sample costs are measured in grammar size and rule thickness. Update times refer to the learner of Lemma 3.9 and are measured in the cost of the text prefix read so far.

階数上限を固定すれば、演算子の構成と所属判定は $\mathrm F_s$ が失敗しても多項式時間。命題3.4はこの二つを先に述べ、標本費用の直前に分類条件を置く。二分化は費用の証明で用いる。実行時に学習器に目標文法を渡さない。

## 4　学習の主張を誤読させない四つの修正

**要旨、main.tex 73–91行。** 結果の主語を揃える。次は置換案。現行の英文よりも、読者が正例だけから何を求めるかを先に示す。

> How long must positive examples be to determine the language generated by a grammar? Fix a morphism from nonempty words onto a finite semigroup. Two tuples of the same componentwise type must have identical distributions whenever they share an accepting context. We impose this condition for every arity up to $d$ and allow grammars of fan-out at most $f\le d$.
>
> At one hole, a single reconstruction operator admits characteristic samples of polynomial total cost exactly when any two words mapping to the same idempotent outside the minimal ideal commute. Cost is measured against grammar size and rule thickness. If the criterion fails, rank-two CFGs of linear size and rule thickness force an exponentially long word in every characteristic sample for any operator successful on the class. Every semantic locking sequence for an identifying learner must contain that word as well.
>
> Requiring substitution up to at least two holes gives polynomial evidence for every typing, even when we keep the grammar class fixed to CFGs. Two factorizations of one sentence yield a length-preserving reduction to a bounded regular language. A separate argument bounds the length of the examples. In the polynomial cases, at fixed rank, a sequential learner also identifies the class with polynomial update time.

**定義2.8と規則 (S)、pp.7、11。** 定義2.3で文法の言語は正語のみ。§3.2では仮説が $\lambda$ を含み得る。この約束を一度で接続する。

> A presentation describes the positive part of the target. A hypothesis consists of a grammar for positive words and a bit for the empty word. We write $L(H)$ for the full language of a hypothesis $H$. The bit is set exactly when the sample contains $\lambda$.

外部の任意の学習器にまで特定の表現を強制する必要はない。上の規約を本稿の構成に限定し、下界では仮説が表す言語だけを使う。定義2.8(c) は学習器を写像としているので、上界の構成は計算可能、下界の議論は計算可能性に依存しないと明記できる。

**§3.5、pp.14–15。** $e_4,e_3,e_1,e_2$ と $e_4,e_3,e_2,e_1$ を比較する表は残す。二つの列は四語を同じだけ読んでいるが、第一の列では $e_0$ が生成されない。初回重複の一手を次の三文で意味づける。

> The extra update is used to exhibit a short locking sequence. On an arbitrary text, the first repetition may occur too early or may never occur. On the particular sequence listing the distinct members of $F$ and then repeating one of them, the trigger is still available exactly when the full set has been stored.

列を一つ選べることと、任意の提示順で標本の出現と同時に安定することは別の主張である。さらに、この列を読み終えた後は出力文法そのものが固定される。意味的ロックを下界の主張に残すと、より弱い成功条件にも下界が届くことを示せる。

**系7.6、p.29。** 成功する全ての学習器が実行中に必ずその語を生成・要求する、という意味を避ける。

> On the hard family, the same word $w_n$ occurs in every characteristic sample for every operator successful on the class and in every semantic locking sequence for every learner identifying the class.

証明冒頭で「命題3.4で構成と所属判定、補題3.9で逐次更新」と参照を二つに分ける。

## 5　主定理の間に何を説明するか

### p.3　括弧の交換を二つの文脈で検算可能にする

$\mathbf x=(\lfloor,a\rfloor)$ と $\mathbf y=(\lfloor a,\rfloor)$ を本文どおり取る。二度目の文脈を読者に探させず、次を表示する。

$$
\begin{aligned}
E&=\lceil\square a\square\rceil,
& E[\mathbf x]=E[\mathbf y]&=\lceil\lfloor aa\rfloor\rceil\in W_2,\\
C&=\square\lceil a\rceil\lfloor a\square\rfloor,
& C[\mathbf x]&=\lfloor\lceil a\rceil\lfloor aa\rfloor\rfloor\in W_2,\\
&& C[\mathbf y]&=\lfloor a\lceil a\rceil\lfloor a\rfloor\rfloor\notin W_2 .
\end{aligned}
$$

$E$ では同じ文が二通りに切れる。$C$ では同じ二組を交換すると受理が変わる。その直後に $w^4$ の一般形を残す。§4の (M) は同じ原理を非冪のブロックにも使うので、$w^4$ の出現を定理4.5の必要条件と思わせない。

### pp.3、8–9　旧上界と新上界、成長と完成

[4] の型付き厚さの略記は次の形が簡潔で正確。

> The earlier bound uses the maximum, over realized typed nonterminals, of their shortest yield lengths, with a floor of one. Here the representative of a typed nonterminal may lie outside its yield set.

二つの主定理を読んだ直後には次の一段落を置く。

> We use (iii) to find a short representative in a fixed accepting context. Section 3 turns these representatives into evidence. Section 4 proves (i) equivalent to (ii). Sections 5 and 6 prove (iii) from (i) by separate length arguments. A single family in Section 7 proves the converse through (iv) and supplies the lower bounds for Theorem 2.9.

$D_{\bar d,s}$ を過渡型に限る理由は p.18 の自明型付けの例を前置する。$\sim$ は長さ・型・全ての約束言語での分布を揃える正語上の関係。$\simeq_s$ は二穴だけを仮定した全言語についての関係で、定義には長さ条件がない。定理4.5の後には次で足りる。

> Since $\mathcal S_{\bar d}(s)\subseteq\mathrm{Sub}_2(s)$ for $\bar d\ge2$, length preservation gives $x\sim\mathrm{nf}_s(x)$ for every positive $x$. We need only one word of the bounded language in each class. Equivalent inputs may have different outputs.

### p.13　拡張データの一般補題を短くする

learning.tex 310–348行。現行の唯一の適用で $\mathcal Z=\Sigma^*$。文字種や独立検査の拡張を本稿に戻さない限り、次に統合できる。和集合の $K$ は消さない。$\mathrm{nf}_s$ が冪等である必要はない。

> Put $K^+=K\cup\mathrm{nf}_s^{-1}(K)$ and $H_K=\mathcal B_{f,s}(K^+)$. The set $K^+$ is finite and computable because the map preserves length. It is contained in every promised language containing $K$, by Theorem 4.5. If $F_0$ is characteristic for the original operator and $\mathrm{nf}_s(F_0)\subseteq K\subseteq L$, then $F_0\subseteq K^+\subseteq L$. Hence $\mathrm{nf}_s(F_0)$ is characteristic for the new operator.

第4節より先に使うので、ここに「定理4.5は全ての対象で所属と長さを保ち、出力長が $n$ 以下の像の数はある固定多項式以下」と一文を足す。p.14 では具体的な $\operatorname{cnt}_s$ の定義を待つ必要がなくなる。

## 6　証明の難所で必要な中間式

### pp.16、25–26　補題4.3を補題6.6の準備にする

補題4.3の新設は維持する。接頭辞型の最後の再出現まで進み、さらに一文字読む手順が第6節でも働く。節をまたいで、何を記録するかが変わる理由を強調したい。

> Lemma 4.3 starts with a word known to have transient type. A slot need not have transient type. To show that its repeated portions come from transient idempotent fibres, we record which prefix types can be reached after at least one shortening.

$\Phi_i$ を導入した直後に、元の接頭辞と変更済みの接頭辞がどう更新されるかを一式で示せる。

$$
\Phi_0=\varnothing,\qquad
\Phi_{i+1}=\Phi_i y_{i+1}\ \cup\ \Phi_i y'_{i+1}\ \cup\ \{p_i y'_{i+1}\}.
$$

右辺の三項の意味は「以前に変更し今回はそのまま」「以前にも今回も変更」「初めて変更」。既に変更した履歴そのものを保持する必要はない。ここから反復時の閉性が得られ、$p_i e'q_i\ne c=p_i e q_i$ が真の不等号 $e'<e$ を与える。$e$ 自身の過渡性が必要な位置が明確になる。

### pp.19–21　補題5.3を縮め、補題5.4を広げる

補題5.3(b) の各 $k$ に対する詳しい評価は、本文の後続では使わない。異なる総節約量の数を $q$ とおくと、最終値は $n-\mu(\eta)$、正の増分は高々 $\tau_{\rm rule}$ なので

$$
n-\tau_{\rm rule}\le n-\mu(\eta)\le(q-1)\tau_{\rm rule},
\qquad q\ge n/\tau_{\rm rule}.
$$

これで必要な結論が直ちに出る。(c) は記録数の評価に必要なので残す。空いた行を補題5.4の直前に使う。

> The record omits the numbers of copies moved to the heads of the runs. Fix the subtree and a record $\mathcal R$. After replacing the residues by their recorded words, the sentence has the form $C_{\mathcal R}[w_1^{1+p_1},\ldots,w_g^{1+p_g}]$. Only the exponents can depend on the reset selection.

続けて「この文は $L$ に入ればよい。補題5.1が最短性を使うのは元の $\chi$ で、両方の充填をその中に別々に見つけられる」とする。記録から固定されるのは $\sum_\ell (1+p_\ell)|w_\ell|$。各 $p_\ell$ の一致は不要。ここで二穴の移動と $g\le f\le\bar d$ 穴の比較が明確に分かれる。

### pp.21–25　補題6.1から6.5を逆向きにも説明する

節頭ですでに二つの事実を予告している。その後、次の短い説明を置く。

> To bound a long sequence of distinguishable powers, we look for many disjoint intervals admitting the same short replacement. Either a short replacement of smaller image size exists, or the intervals give many decompositions of one fixed exponent. In the latter case we can vary two cuts independently, and the interchange bound limits the number of choices. The former case can recur only a fixed number of times.

| 該当箇所 | 読者が確認すべき一点 |
|---|---|
| 補題6.1 | 四片のうち最初の三片だけを禁止形にするのは、連続二印の左側が第1〜3片のいずれかになるため。 |
| 補題6.2 | 大きい冪から共通の $w^{j-1}$ を文脈へ移す。合同関係を代数的に消去していない。 |
| 補題6.3 | 同じ非終端記号であっても境界ずれが違えば、両端を含む変更後の語を揃えられない。末尾の $U$ 個を使うと左に $2\Delta$ を確保できる。 |
| 補題6.4 Step 1 | $I=\operatorname{Im}(x)$ とすれば $I\widehat s(v_j)x\subseteq I$。小さい像がない仮定より等濃度なので等号。これが各接頭辞の像を揃える。 |
| Step 2 | 二つの端点を固定して初めて、全ての中点で和が同じ $\Delta$ になる。 |
| Step 3 | 交換補題は文全体の長さを用いるから、短い外側文脈が要る。 |
| Step 4 | 次の片の先頭の $z$ を使う。右消去を仮定しない。 |
| 補題6.5 | 変更の対象は常に元の $w^R$ の窓。像サイズの種類数と $\gamma_\ell$ を先に固定してから $c_\ast$ を選ぶ。 |

**Step 4 の挿入案。** 次の片を $\alpha_j=zt$ と書く。ここだけ一段展開する。

$$
\alpha_i\alpha_j\beta_i\beta_j z
=(\alpha_i z)t\beta_i\beta_j z
\equiv w^{o_i}zt\beta_i\beta_j z
=w^{o_i}\alpha_j\beta_i\beta_j z .
$$

この一段で、次の片を元通り残したまま反復できる理由が分かる。さらに一つの添字だけを変えると $2\Delta$ がずれ、同じ外側文脈が二つの区別可能な冪を受理することになる。この段階で補題6.1の禁止形が初めて使える。

### pp.26–28　下界は部品の役割を先に示す

> The noncommuting words supply two distinct blocks of the same length. The smaller idempotent marks the presence of a unary branch. A marker fixes the codeword boundaries, and repeating the tag lets us read a source letter even when a cut removes part of one tag.

符号式の四つの部品に下括弧を付ける。補題7.3には次を足す。

> The first mismatch lies in the first tag of the first differing codeword, and the last mismatch lies in the second tag of the last differing codeword. At least one complete codeword lies strictly between these two boundary codewords by Lemma 7.1. Its marker fixes the alignment at every occurrence of the factor.

$s_{\mathrm U}$ では両方の単項括弧を印付きとし、符号では開き単項括弧だけを $e'$ に送る。両者は各 $W_n$ の文全体で「単項分岐があるか」を同じように判定する。任意の因子の型が一致するとは主張しない。符号化した言語自体の一穴条件を補題7.3で独立に示すことが重要である。

## 7　削る箇所と残す箇所

| 操作 | 箇所 | 保持する内容 |
|---|---|---|
| 番号を外す | 補題2.2、classification.tex 281–292行 | 「同じ型を受理する一つの文脈が決めるのは一つの分布類」。後の4参照を定義2.1(c)へ。 |
| 後置する | 補題2.6、同453–477行 | 非隣接化の定量的保証と、対象が正規化後の非終端記号という注意。 |
| 一か所にまとめる | $D_n$ の説明、pp.2、8、12 | 導入と代表の定義直後を残し、p.12 は同一言語の例に置換。 |
| 直接証明に統合 | 補題3.7と命題3.8 | 長さ保存、逆像の有限性、全ての約束言語に対する所属保存。 |
| 位置を変える | 系4.7 | 定理4.5から成長個数の議論を先に閉じる。ブール判定の新しい帰結は見出しを残す。 |
| 一式にする | 補題5.3(b) | 必要な異なる総節約量の数。 |
| 語に戻す | 補題6.3の $d_0$ | すべての site が同じ長さであること自体は残す。 |
| 題名を変える | 系7.5、7.6 | “Computable representatives and exponential growth” と “Update time and unavoidable examples” が候補。 |
| 保留する | 補題3.5、5.1、6.1、7.1、7.2 | 標準的に見えても、正の最短長、別の文脈、可変長、空因子、非整列切断の処理に固有の仕事がある。 |

**改稿後の通読テスト。** p.3までに「なぜ型を先に知っていても難しいか」、p.9までに「何を固定し何を一様に抑えるか」、第3節で「何がデータだけから作れるか」、第5節で「どの文の最短性を使うか」、第6節で「像が下がらないとなぜ窓が長くなれないか」、第7節で「なぜ元のアルファベット上の任意の切断に耐えるか」に、それぞれ一文で答えられるかを確かめる。

---

**検証範囲。** 英語版31頁と対応 TeX、TCS #1 査読メールと改訂回答を照合した。追加例は一般の $n$ について上の式(1)で証明し、$1\le n\le5$ で $W_n$ を全列挙して標本の包含・必須語・削除後の比較を確認した。語数と費用は $1\le n\le50$ も検算した。挿入案は別コピーで組版した。注釈版の頁番号は挿入前の原稿に対応する。新規の外部文献調査、全証明の形式検証、日本語版の同期、投稿ファイルの変更は対象外。
