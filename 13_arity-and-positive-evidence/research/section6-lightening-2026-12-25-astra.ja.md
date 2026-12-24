| 問い | 結論 | 減るもの（補題・段・仮定・語数） | 代償（次数・一般性） | 確信度 |
|---|---|---|---|---|
| 1 最下節点 | 採用を勧める | 6.8 の等長性と比較不能性の別証明、三仮定 | 局所上界に高さ $h$ が一因子増える | 高 |
| 2 異なる変更語 | 不採用 | 同型だけで 6.9 Step 4 は通らない | 同じ分布まで仮定すれば可 | 高 |
| 3 共通化 | 採用を勧める | 冪の導出を三回から一回、走査を二回から一回。英語本文 128 語減 | 共通補題一つ増、次数不変 | 高 |
| 4 次数との交換 | 採用を勧める | 6.8 全体、6.9 の三重一致・平均計算、最短版で 6.6 と周期・6.7 の剰余 | 問1と同じ高さ一因子。最短版は一般性を失う | 高 |
| 5 別証明 | 未解決 | 指数和による計数は成立 | 短い語の供給を確認中 | 中 |

# 論文13 §6　一穴の長さ上界の証明を軽くする

基準は main の a36562e30e56f6b5ac89a11d40082bb27681d6d6。行番号はこの版の period.tex による。classification.tex の定義と定理 2.8・2.10、learning.tex の二分形、growth.tex の最短性・高さ、[前回の記録](minimal-ideal-shortcut-2026-12-24.ja.md)を照合した。以下は手証明の提案で、Lean 検証は未実施。本文と Lean の変更はない。

$N=N_{\rm nt}$、$\tau=\tau_G$（非終端記号ごとの最短長の最大）、$h$ は部分木の高さ（節点数）、$t=|w|$、$D=(2h+1)\tau$、$\Pi=D+N\tau$、$J=J_S$、$d=|S|!$ と書く。穴数は 1。$\equiv$ は型と分布の一致。正の語に関するこの合同を使う。空の隙間の型には $\widehat s$ を使う。後の問で先の案を置き換える場合、各案の費用は単独でも読めるように記す。

## 問1　最下節点を取る案は成立する

### 補題6.8 改（主張と証明、旧257–317行）

正の産出をもつ二分 CFG の成功木の高さ $h$ の部分木内に $w^R$ があるとする。$w$ は正の語、$B\ge2,\ U\ge5$ は整数。任意の連続 $3U$ コピーの末尾 $U$ コピーの中に、同じラベル $X$ をもつ比較不能な二分岐節点が

$$
 n\ \ge\ \frac{1}{2hNt^2}
 \left(\frac{U-4}{B+2}-2h-1\right)
$$

個以上ある（右辺が非正なら空族を許す）。各産出長は $T=t(B+2)$ 以上。各産出を外向きにコピー境界まで丸め、さらに左右に各一コピー加えた区間を site とする。これらは上記 $U$ コピー内で互いに素で、左右の丸め長は共通。任意の部分族で節点を $X$ の同じ導出に取り替えると、選んだ各 site は同一語になる。

**証明。** 両端に二コピーずつ残し、中央の $U-4$ コピーを部分木内の極大な全体部分木で被覆する。各境界をまたぐ親は一経路上にあり、一親から被覆に入る子は高々一つ。全体が根の場合も含めて森の根数 $k$ は $2h+1$ 以下である。

1. 森の中で産出長が $T$ 以上の節点を大と呼び、大きい子をもたない大節点だけを選ぶ。単項規則では長さが変わらず、字句規則の長さは $1<T$。従って選ばれるのは二分岐節点である。子孫の長さは増えないので選択節点は比較不能。
2. 選択数を $n''$、大きい二分岐節点の総数を $b$ とする。どの大節点からも大きい子を下り続けて選択節点に着く。よって $b\le hn''$。長さが初めて $T$ 未満になった所で各枝を切った森の葉数は $k+b$（単項節点は葉数に寄与しない）。全葉が $T$ 未満なので
   $$(U-4)t<(k+b)T\le(2h+1+hn'')T.$$
   $n''=0$ ならこれで十分。
3. ラベルと左右の丸め長で高々 $Nt^2$ 組に分け、最大組の語順で第 1,3,5,… 番を残す。奇数個のとき切り上げるので $n\ge n''/(2Nt^2)$。これと直前の式から主張の下界を得る。間に飛ばした一産出があり長さは $T\ge4t$、両方からの延長は各 $2t$ 未満。従って重ならず、外端の余白にも収まる。
4. 左側には $w$ とその固定長の接尾辞、右側には固定長の接頭辞と $w$ が付く。中心の新しい産出が同じなら全体が同じになる。比較不能性により同時に接ぎ替えられる。以上で証明を終える。

旧291–302行の二段を除く。旧313行の「等長だから」は不要である。$L\in\mathrm{Sub}_1(s)$、$s(w)=e=e^2$、$R\le\rho_L(w)$ はこの補題からすべて外れる。$F_s$ も不要。

### 補題6.9 の全段の照合

**前提の修正が必須。** 旧327行の参照だけでは三仮定が失われる。6.9 にこの三つを直接書く。6.9 は任意の互いに素な整列区間を許し、そもそも 6.8 の等長な出力に限定していない。

| 行 | 使う情報と検証 |
|---|---|
| 334–338 | $[l_*,r_j)$ の末尾 $[l_j,r_j)$ を替えると $w^{l_j-l_*}z$。$r_j$ は切る場所だけを決める。 |
| 340–348 | 各隙間 $[r_j,l_{j+1})$ は空でもよい。被覆後は各長さ $\le D$。共通語の長さ上限 $F$ と合わせ $\Lambda_0=n_0(F+D)$。 |
| 350–358 | 型の積と $p_a=ux,\ p_a\mu=p_a$ による 6.1 の消去。長さは現れない。 |
| 360–366 | 同一の $[l_a,r_b)$ に対する二通りの変更を比較。末尾だけなら $w^{l_b-l_a}z$。$b,c$ も同様。両端の site 幅の比較はない。 |
| 368–373 | 三つ組の二重計数は添字だけを使う。$o_i$ の相異性は左端の狭義増加による。 |
| 375–382 | $l_c\ge2U,\ \Delta\le U$ から $l_*\ge0$。$r_c$ は右外側の始点。短い文脈を作る際にも幅は自由。 |
| 384–402 | 次の片の先頭の $z$ を使う。書換え後もこの $z$ を残すので、変更前の site 幅に依存しない。 |
| 403–411 | 全長は変更後の語と外側から評価。指数差は $o_i-o_j$ または逆符号で、$0<|o_i-o_j|<\Delta$。$3\Delta\le R$ と 6.6 で排除する。 |

従って右端も切断・被覆には使うが、数値としての幅の一致は使わない。

### 補題6.10 改（主張と完全な証明）

$F_s$ を仮定する。$L=L(G)\in\mathrm{Sub}_1(s)$、$G$ は trim な二分 CFG、各非終端記号の最短産出長は $\tau$ 以下とする。成功木の高さ $h$ の部分木内に $w^\nu$ があり、$s(w)=e=e^2$ とする。このとき

$$
 R=\min(\nu,\rho_L(w))=O_{s,w}(hN^2\Pi^3).
$$

**証明。** 初めの $R$ コピーに限り、$U=\lfloor R/3\rfloor$ とする。$U<5$ なら $R\le14$。以下 $U\ge5$ とし、6.7 の $q=|S|t+1,\ B=q(\lfloor D/t\rfloor+3)$ で初めの $3U$ コピーに 6.8 改を適用する。空族なら下界から $U\le4+(B+2)(2h+1)$。空でない場合、一つの選択節点内で内向きに丸めると失う長さは $2t$ 未満なので $B$ コピーを確保できる。6.7 によりその中の整列区間を型が $J$ に属する長さ $\le q(D+2t)$ の語に替える。節点内の残る両側もそれぞれ被覆で長さ $\le D$ にする。三つの変更は節点内に閉じ、一つの $X$ の導出を与える。

これを全選択節点に再生すれば、各 site で同じ語 $z$ が得られる。外に足した部分を含め $|z|\le F=q(D+2t)+2D+4t$。$J$ はイデアルで先頭に $w$ があるから $x=s(z)\in J,\ ex=x$。上記の三仮定を明記した 6.9 により $n=O_s(N(F+\Pi)^2)=O_{s,w}(N\Pi^2)$。空族を含めて

$$
 U\le4+(B+2)(2h+1+2hNt^2n)=O_{s,w}(hN^2\Pi^3).
$$

$R\le3U+2$ で結論が出る。$\square$

節末では $H=H_{\rm ht},\ \Pi_*=(2H+1+N)\tau_{\rm rule}$ として旧 $mN^2\Pi_*^3$ に $H$ を掛ければ足りる。$H=O(N(m+1)^2)$ なので主項の粗い上界は $mN^5(m+1)^6\tau_{\rm rule}^3$ から $mN^6(m+1)^8\tau_{\rm rule}^3$ へ（総次数 15 から 18）。定理 2.8・2.10 の主張は不変。

## 問2　異なる $z_i$ にそのまま置き換える案

型だけを同じ $x=ex\in J$ にそろえても足りない。Step 1 で実際に得るのは

$$
 \alpha_i z_{b_i}\equiv w^{o_i}z_{b_i},\qquad
 \beta_i z_c\equiv w^{\Delta-o_i}z_c .
$$

$\alpha_j$ の先頭は $z_a$。従って394行の因数分解には $z_a$、395行の合同には $z_{b_i}$ が必要になる。さらに $\alpha_j$ の直後は $z_{b_i}$（必要なのは $z_{b_j}$）、$\beta_i$ の直後は $z_{b_j}$（必要なのは $z_c$）。最後だけは $z_c$ が合う。共通の $\equiv$ 類があれば、例えば $\alpha_i z_a\equiv\alpha_i z_{b_i}\equiv w^{o_i}z_{b_i}\equiv w^{o_i}z_a$ とでき、各変更後に合同で同一代表に直すこともできる。よって字面の一致は必要条件ではない。

### 型の一致では実際に偽になる例

$w=\mathrm a$、$s$ は $\mathrm a$ を $1$、異なる文字 $b_1,\dots,b_5$ をすべて零 $\zeta$ に送る $\{1,\zeta\}$ への型付け。$J=\{\zeta\}$、$F_s$ は成立。言語を

$$
 L=\mathrm a^{10}\{\mathrm a,b_1\}\{\mathrm a,b_2\}\cdots\{\mathrm a,b_5\}
$$

とする。各位置に独立な字句規則を置き二分結合すればよい。全語が長さ 15。共通文脈の同型の二語は等長で、型 1 なら同一。型 $\zeta$ なら各語中の添字付き文字が絶対位置を一意に決め、共通文脈があるので両者の開始位置は同じ。残りの各位置の選択は独立であり分布は一致する。従って $L\in\mathrm{Sub}_1(s)$。$\rho_L(\mathrm a)=\infty$ で、$R=15,\ U=5,\ n=n_0=5$。末尾五箇所を $z_i=b_i$ に替えられる。全接頭辞型は $\zeta$ で、連続三箇所 $1,2,3$ は $\alpha=b_1,\ \beta=b_2$ により

$$
 b_1b_2\equiv\mathrm a b_2,\qquad b_2b_3\equiv\mathrm a b_3
$$

を満たす。しかし $b_1b_1$ は出現せず $\mathrm a b_1$ は出現するので $b_1b_1\not\equiv\mathrm a b_1$。実際 $i=j$ として $b_1b_1b_2b_2b_3$ は出現せず、$\mathrm a^4 b_3$ は出現する。402行も偽である。これは置換規則の反例であり、異なる変更語を許す別の個数上界への反例ではない。後者の一般的な最良上界は未確認。

## 問3　接頭辞への復帰をまとめる

同じ記録をもつ二切断点間を「復帰区間」と呼ぶ。空接頭辞の型は新単位元とする。共通化の鍵は、過渡的な $e$ に対し $s(v)e=e$ なら **$v$ 自体** も $z_e$ の冪になること。$v u^d$ と $u^d$ の原始根を別々に求める必要がない。6.7 の $v$ に当たるのが元の $w$ である。6.3(a) と 6.11 には同じ切断点の走査も一度だけ証明する。6.11 ではさらに、変更済み集合が元の型を含まないことを先に使い、旧478–482行の逐次更新式と492–493行の接尾辞を付けた二積の比較を除ける。以下の英語は語数の測定対象であり本文には未反映。記号は上記の略記を使い、原始根の事実は classification.tex 526–531 行による。

### 共通補題（英文比較用の全文）

#### Return intervals

Assume $F_s$. Label cuts between positive blocks, including both ends, by records containing the prefix type. For equal records at $i<j$, let $u$ be the intervening word and $p$ the common prefix type. Then $e=s(u)^{|S|!}$ is idempotent and $pe=p$. If $e$ is transient, $u$ and every positive $v$ with $s(v)e=e$ are powers of the same fixed primitive word $z_e$. If all returns have transient idempotents and there are $K$ records, the product splits into at most $K$ such powers and at most $K$ single blocks.

**Proof.** The return gives $ps(u)=p$, hence $pe=p$ by the factorial power property. Both $u^{|S|!}$ and $vu^{|S|!}$ belong to the fibre of $e$, hence are powers of its primitive root by $F_s$. Cancellation and uniqueness of primitive roots give the claim. From each cut jump to its record's last occurrence, then read one more block if possible. Each starting record is exhausted in one step.

#### 6.3(a)

Record prefix types at letter cuts. A returning prefix has transient type since the whole word does, so $pe=p$ forces $e$ transient. The return lemma gives finitely many sequences of letters and power bases. Star each factor and concatenate these expressions to obtain one bounded regular cover.

#### 6.7

Divide the interval into $q$ blocks $w\,w^a\,w$ with $a=\lfloor D/|w|\rfloor+1$. Reduce each middle by its cover to length at most $D$. Each block shrinks and its new length is at most $D+2|w|$. Record prefix type and length modulo $|w|$ after each changed block. Two records agree. Write $e_{\rm ret}$ for its idempotent. For this return, if $e_{\rm ret}\in J$ then $p=pe_{\rm ret}\in J$, so change just the prefix through the earlier cut. Otherwise $s(w)e_{\rm ret}=e_{\rm ret}$ since the return starts with $w$ of idempotent type. The return lemma and divisibility of its length by $|w|$ make it a positive power of $w$. Changing just the returning blocks contradicts Lemma 6.6.

#### 6.11

Cut into blocks of $D+1$ letters and a shorter tail. Each block can independently be shortened by its cover. Record the unchanged prefix type $p$ and the set $A$ of prefix types obtainable by changing at least one preceding block. No record has $p\in A$, since restoring the unchanged suffix would contradict minimality.

For a return write $y=s(u)$ and let $b$ be the type after shortening every returning block. Equality of records gives $pb\in A$ and $Ay\cup Ab\subseteq A$. Hence $pe=p$ and $p(ebe)^{|S|!}\in A$. The idempotent $(ebe)^{|S|!}$ is therefore strictly below $e$, making $e$ transient by Lemma 6.2.

Apply the return lemma with $K=(|S|+1)2^{|S|}$, excluding the tail. Single blocks and the tail cost $O_s(D)$ letters. Group each primitive power into blocks $z_e^{|S|!}$ of idempotent type, leaving bounded remainders. Reduction to positive residues for finite periods preserves type by idempotence and distribution by congruence, giving the stated bound on each exponent in the reduced expression. The original powers occur in the given tree.

### 語数と採否

[計測コード](checks-2026-12-25/count.py)・[出力](checks-2026-12-25/count.txt)。旧版の主張と新旧共通の記号説明は双方から除き、新設する主張は全額算入した。左が英文の語数、括弧内が各数式を一単位として加えた数。番号、見出し、引用キーを除く。式内部の長さは測らない。

| 範囲 | 旧 | 新 |
|---|---:|---:|
| 共通補題（主張・証明） | 0 | 128 (148) |
| 6.3(a) 59–74行 | 131 (155) | 45 (47) |
| 6.7 235–254行 | 122 (163) | 88 (101) |
| 6.11 470–514行 | 276 (319) | 140 (156) |
| 合計 | 529 (637) | 401 (452) |

差は 128 語（数式込みでは 185 単位）。これは全文差であり、全差を共通化だけに帰してはいない。過渡性を得る理由は依然として別々で、6.7 は $J$ に入る側を成功として使い、6.11 は $p\notin A$ と $p(ebe)^d\in A$ を使う。共通化の数学的な削減は、原始根を得る三つの導出を一つにし、二つの貪欲走査の停止と回数の証明を一つにする点である。次数は同じ。採用するなら 6.3 の直前に置ける。

## 問4　平均と外側をどう扱うか

### 6.9 Step 2　短い二片を個別に作る

三つ組を定義しなくてよい。$k=|S|$ とし、$a<b$ に対し、$z$ で始まる長さ $\le(k+1)(F+D)$ の $\gamma$ があり

$$
 \gamma z\equiv w^{l_b-l_a}z
$$

なら $a\to b$ とする。任意の $k+1$ 箇所にはこのような対がある。実際、それらの変更と隙間の被覆を行い、各 $z$ の末尾で接頭辞型を取る。同じ型の二箇所 $a,b$ を選ぶ。先の型を $ux$、増分を $\mu$ とすれば $ux\mu=ux$、従って 6.1 より $x\mu=x$。先の $z$ から後の $z$ の直前までを $\gamma$ とすると、$\gamma z$ と末尾だけを替えた $w^{l_b-l_a}z$ は同じ型 $x$ で同じ外側に入る。これで矢印を得る。

左から走査し、既に残した点から矢印が来ない点だけを残す。残る集合 $A$ 内に矢印はないので $|A|\le k$。右からは、既に残した点へ矢印を出さない点だけを残して集合 $C$ を作る。同様に $|C|\le k$。$A\cup C$ 外の各 $b$ には $a\to b\to c$ となる $a\in A,c\in C$ がある。従って $n>2k$ なら同一端点対に少なくとも

$$
 M\ge(n-2k)/k^2
$$

個の中点がある。二つの矢印の証人を $\alpha_i,\beta_i$ に取ればよい。これらを一つの変更で同時に作る必要はない。Step 4 では各合同を個別に使うからである。旧368–373行の三つ組の重複度・二項係数による平均は不要。最後の有限鳩の巣は残る。旧 $n_0=2k+1$ を用いる三重一致も二重一致で足りる。上界は $n\le 2k+3k^2N(\Lambda+1)^2$。この案の利点は二つの証人を独立に選べることで、走査が二回増える。

### 6.9 Step 3　全木の高さを使う

定理の用途に限れば、6.7–6.10 の高さを最初から 4.2 の成功木全体の高さ $h\le H$ に取る。$\Delta=l_c-l_a$ として $[l_c-2\Delta,r_c)$ の末尾だけを変更し、その区間の外の接頭辞・接尾辞を元の木の被覆で縮める。$l_c\ge2U\ge2\Delta$ なので範囲内であり、三つの変更は独立である。これで $w^{2\Delta}z$ の外側は合計 $2D$ 以下。旧378–381行の依存経路・ラベル非反復・兄弟の最短産出の三点は消え、$\Pi$ も $D$ でよい。部分木だけが低い場合の評価は失う。定理の次数に悪化はない。

局所性を残す場合は 2.4(a) を根ラベルに直接適用して外側を $2D+\tau_{\rm rule}(G)$ 以下にできる。二分形で各左辺につき右辺は高々 $|\Sigma|+N+N^2$ 通りなので重複規則を除けば $|G|=O_\Sigma(N^3)$。2.4(b) より $2D+\tau_{\rm rule}(G)=O_\Sigma(D+N^3\tau)=O_\Sigma(N^2\Pi)$。これだけを用いる粗い評価なら 6.9 は $O_s(N^5(F+\Pi)^2)$、問1の 6.10 は $O_{s,w}(hN^6\Pi^3)$ となる（さらに $N^4$ 増）。この粗い評価は全木版より勧めにくい。

**外側の評価を単に削る案は不採用。** 6.5 の $k=1$ の左の切れ端は $u_0$ の接尾辞で、$k=3$ の右の切れ端は $\beta_jv_0$ の接頭辞になり得る。例えば $A_0\to a,\ A_{i+1}\to A_iA_i\mid a$ の下で $A_n$ を左に置き、右に四つの一文字片を順に左結合する木では、最初の二印を覆う最下節点が $a^{2^n}$ まで全部含む。高さと最短産出長だけからその木の切れ端長は評価できない。これは区間の幾何の例で、6.5 の全仮定への反例ではない。従って現行の記録数の証明では短い外側を得る操作自体は残す。

### 6.8 を使わない方法（問1の上界を維持）

**こちらを問1の差替えより優先する。** 一つの区間から一つの節点しか要らない。6.10 の $U$ コピーを幅

$$
 W=4+(2h+1)(B+2)
$$

の連続区間 $\lfloor U/W\rfloor$ 個と端数に分ける。各区間の左右二コピーを除く。内部の被覆に入る部分木は高々 $2h+1$ 本なので、その一本の産出長は少なくとも $(B+2)t$。これを外に丸めて左右一コピーを加えれば区間内に収まる。別区間の節点とは自動的に比較不能で site も互いに素。ラベルと左右の丸め長が同じものを取って

$$
 n\ge\lfloor U/W\rfloor/(Nt^2).
$$

一つの節点の内部で 6.7 と両側の被覆による短い導出を作り、共通ラベルで再生する（問1の 6.10 改の証明と同じ）。$n=0$ の場合も含め $U<W(1+Nt^2 n)$ である。6.9 より $R=O_{s,w}(hN^2\Pi^3)$。大節点の森の切詰め、祖先の計数、等長性、比較不能性の別証明、一つおきの間引きが全部消える。6.9 は 6.8 の補題番号参照を外し、その仮定を自立させる。これは一般の局所周期を残す場合にも使える。

### 定理だけに絞ると周期も剰余も不要

以下はもう一段の削減。4.1 と 4.2 の $\chi$ の一つのスロット内にある $w^\nu$ に限定し、$s(w)=e=e^2$ とする。

1. **6.6 を外す。** どの文脈も $w,\ldots,w^\nu$ の異なる二語を受理しない。いずれも同じ型でスロット内に出現するから 4.1 そのものである。従って $R=\nu$ と置き、6.9 の最後も 4.1 を使う。6.11 の末尾は冪等な基底を得た所で終える。周期の定義、正剰余への置換、節末の $\nu\le\rho_L(w)$ の確認をすべて除く。
2. **6.7 の代わりに次の直接構成を使う。** $a=\lfloor D/t\rfloor+1,\ Q=|S|(d-1)+1,\ B=Q(a+2)$ とする。節点内の $B$ コピーを $Q$ 個の $w\,w^a\,w$ に分け、各中央を被覆により長さ $\le D$ にできる。変更後のブロック型はすべて $x=exe$ の形。うち $d$ 個を同型 $x$ にそろえ、その $d$ 個だけを変更する。未変更のブロック型は $e$ で $ex=xe=x$ だから、変更後の **全** $B$ コピーの語 $y$ は型 $f=x^d=f^2\le e$ であり、$|y|<Bt$。もし $f$ が過渡的なら $y,wy$ はともに型 $f$ で可換。従って $y,w$ は共通の原始語 $r$ の冪。$y=r^i,w=r^j$ とすると $f=f^j=s(y^j)=s(w^i)=e^i=e$。これは同じスロット型を保つ真の短縮で、最短性に反する。よって $f\in J$。この $y$ をそのまま用い、節点内の両側を被覆で縮めれば共通語の長さは $Bt+2D+4t=O_{s,w}(D)$。この構成には接頭辞型の復帰、長さの剰余、部分区間の選択がない。固定定数 $Q$ は階乗を含むが次数は不変。
3. **結論。** 上の幅 $W$ の議論、全木の被覆と 6.9 を使えば $\nu=O_{s,w}(hN^2D^3)$。$h=H,\ D_*=(2H+1)\tau_{\rm rule}$ で
   $$|\chi|=O_s\bigl(m(1+D_*+HN^2D_*^3)\bigr).$$
   失うのは一般の成功木における局所周期評価で、定理 2.8・2.10 には影響しない。問3の語数差は旧 6.7 を残す場合の比較であり、この案への加算はしない。

この案ではなお 6.5 の交換と 6.9 の二片を使う。問5で問う独立の別証明とは区別する。

## 問5　独立な指数の和を数える方法

### まず計数だけを切り離す

$\chi$ の同一スロットに $w^R$ があり、$s(w)=e=e^2$ とする。正の語 $z$ と、$M$ 個の異なる指数 $a\in[1,R/8]$ を考える。各指数に長さ $\le P$ の語 $C_a$ があり、$C_a$ は $z$ で始まり、$C_a z\equiv w^a z$ とする。$1\le r\le R/2$ の各整数に対して $w^r z$ を受理する長さ $\le P$ の外側があるとする。$M>0$ なら $|z|\le P$。

四つを独立に選ぶと $M^4$ 通り。総和は高々 $R$ 通りなので、ある $r$ に少なくとも $M^4/R$ 通りが集中する。その一つの外側 $u,v$ を使う。$C_a$ の直後には常に $z$ があり、左から順に合同を使うと、任意の列に対して

$$
 C_a C_b C_c C_d z\equiv w^{a+b+c+d}z .
$$

従って $uC_a C_b C_c C_d zv$ が受理されるのは総和が $r$ の場合に限る。異なる総和が受理されれば、外側 $u,\ zv$ がスロット内の異なる二冪を受理して 4.1 に反する。

各列について成功木を一本取り、四つの語の先頭のうち二つ以上を含む最下節点を選ぶ。その子は左右一つずつを含む。従ってある $j\in\{1,2,3\}$ の第 $j$ 語が丸ごと入り、左右の余分な部分は直前と直後の語の一部に限られる（両端では $u$ と $C_d zv$ を使う）。$j$、節点ラベル、左右の余分な長さ、および **隣接する添字二つ** を記録する。$j=1$ なら隣接するのは第2語だけなので第3語の添字も記録する。全長は $\le6P$。

同一記録なら両端の文字列が一致する。節点を接ぎ替えれば第 $j$ 語だけを替えられるため、その指数も一致する。残る一つは総和が決める。よって

$$
 M^4/R\le 3N(6P+1)^2M^2,\qquad
 M^2\le 3RN(6P+1)^2 .
$$

これは列の個数の計数で、符号が一意復号可能という仮定は要らない。木の切断自体は 6.5 と共通だが、添字 $i,j,i,j$ の配置も、同一の $\Delta$ の分割も仮定しない。短い語を $R$ に比例する個数（多項式の損失まで）用意できれば閉じる。
