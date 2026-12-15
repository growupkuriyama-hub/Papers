# RESULTS：論文13 段階6 独立数学研究（Claude，第2試行）

日付：2026-12-15　基準コミット（main）：`9159c249855ede270a728d0c31eb7aaa4eb73e9c`

記法は `PROBLEM.md` に従う。$\equiv$ は $\equiv_{L,s}$、$\rho=\rho_L(A)$。語の型が空語にかかるときは $S^\sharp$ の単位元を使う。
「証明済み」は本ファイル内に全称証明があるもの、「有限検査」は `checks/` のコードで小さな場合を数え上げたものを指す。

## 0. 要約

| 区分 | 内容 |
|---|---|
| 証明済み（共通） | 補題1–6：$\equiv$ は合同関係、消去補題、局所周期の周期構造、枠補題、整列ポンピング |
| 証明済み（目標B，弱形） | 定理B1：$\min(\nu,\rho)\le h\,2^{N\lvert A\rvert^2}/\lvert A\rvert$（$\tau$ を使わない指数型評価） |
| 証明済み（下界） | 定理LB：層状言語族。目標Bの $\tau$ 指数は少なくとも $\ell$ 必要。目標Aは $\mathrm F_s$ なしでは偽 |
| 証明済み（目標A，部分） | 補題A1（$\mathrm F_s$ の構造）、命題A2（指数型の基準評価 $2^{N\lvert S\rvert-1}$） |
| 未証明 | 目標A・目標Bの多項式評価そのもの（§4 に最小の障害を記す） |

## 1. 共通の基本補題（証明済み）

**補題1（合同性）.** $u\equiv v$ ならば任意の $x,y\in\Sigma^*$ で $xuy\equiv xvy$。
*証明.* $s$ は準同型なので型は一致する。$\mathcal D(xuy)=\{(p,q):(px,yq)\in\mathcal D(u)\}$ で、右辺は $\mathcal D(u)$ だけで決まる。∎

**補題2（実現型の類）.** $u,u'\in L_G(X)$、$s(u)=s(u')$ ならば $u\equiv u'$。
*証明.* $X$ はある成功導出木に現れるので、終端語 $p,q$ で $pu_0q\in L$（$u_0\in L_G(X)$）となる。$X$ の部分木を取り替えれば $puq,pu'q\in L$。共通文脈があるので一穴代入可能性による。∎

**補題3（消去補題）.** $m,d\ge1$、$(p,q)\in\mathcal D(A^m)\cap\mathcal D(A^{m+d})$ ならば $A\equiv A^{1+d}$。
*証明.* $(pA^{m-1},q)\in\mathcal D(A)\cap\mathcal D(A^{1+d})$。$e$ は冪等なので $s(A^{1+d})=e=s(A)$。代入可能性による。∎

**補題4（周期構造）.** $\mathcal D(A)\neq\varnothing$ とし $\Delta=\{d\ge1:A\equiv A^{1+d}\}$ とおく。$\Delta=\varnothing$（$\rho=\infty$）か、$\Delta=\rho\mathbb Z_{>0}$。
*証明.* 補題1より $\Delta$ は加法で閉じる。$d_1<d_2$ が $\Delta$ に属せば $A^{1+d_1}\equiv A\equiv A^{1+d_1+(d_2-d_1)}$。$\mathcal D(A^{1+d_1})=\mathcal D(A)\neq\varnothing$ なので補題3から $d_2-d_1\in\Delta$。∎

**補題5（枠補題）.** $k_1,k_2\ge1$、$k_1\ne k_2$ とする。語 $zA^{k_1}z'$ と $zA^{k_2}z'$ が文脈を共有すれば、$\rho\mid\lvert k_1-k_2\rvert$。
とくに、ある非終端記号 $Y$ が $zA^{k_1}z'$ と $zA^{k_2}z'$ を産出すれば（型はともに $s(z)\,e\,s(z')$）、同じ結論が成り立つ。
*証明.* 共有文脈 $(p,q)$ について $(pz,z'q)\in\mathcal D(A^{k_1})\cap\mathcal D(A^{k_2})$。補題3・4による。後半は補題2による。∎

補題5の要点：$A$ の冪の前後にある $z,z'$ は任意の語でよく、$A$ の冪の型は $k\ge1$ によらない。

**補題6（整列ポンピング）.** 成功導出木の産出語を $W_1A^\nu W_2$ とし、領域 $R$ を $A^\nu$ の位置区間とする。$R$ に含まれる節点 $U$ に注釈
$$\lambda(U)=(\text{ラベル},\ (\text{始点}-\alpha)\bmod\lvert A\rvert,\ (\text{終点}-\alpha)\bmod\lvert A\rvert)$$
を付ける（$\alpha$ は $R$ の始点、終点は排他的）。$R$ 内の祖先 $U$ と子孫 $U'$ が同じ注釈を持ち、区間長が $\lvert I_U\rvert>\lvert I_{U'}\rvert$ ならば、$d=(\lvert I_U\rvert-\lvert I_{U'}\rvert)/\lvert A\rvert$ は正整数で、$\rho\mid d$。
*証明.* $U\Rightarrow^*xU'y$ で、$\lvert x\rvert,\lvert y\rvert\equiv0\pmod{\lvert A\rvert}$。$U'$ の部分木を $U$ の部分木の写しに替えると $x,y$ が一回ずつ増える。周期 $\lvert A\rvert$ の語に、直前の長さ $\lvert A\rvert$ の倍数の区間の写しを挿入しても周期は保たれ、先頭の $\lvert A\rvert$ 文字は $A$ のままである。よって新しい産出語は $W_1A^{\nu+d}W_2\in L$。$(W_1,W_2)\in\mathcal D(A^\nu)\cap\mathcal D(A^{\nu+d})$ なので補題3・4による。∎

**補題6′（非入れ子版）.** $R$ 内の二節点（入れ子でなくてよい）が同じ注釈を持ち、区間長がともに $\ge2\lvert A\rvert$ ならば、$\rho$ は長さの差$/\lvert A\rvert$ を割る。
*証明.* 産出語は $\sigma A^{k_i}\pi$（$\sigma,\pi$ は注釈のずれで決まる $A$ の接尾辞・接頭辞、$k_i\ge1$）の形で、同じ非終端記号から出て型も等しい。補題5による。∎

## 2. 目標B

### 定理B1（証明済み，指数型）

$M=N\lvert A\rvert^2$ とおく。目標Bの仮定のもとで（$\mathrm F_s$ も $\tau$ も使わない）
$$\min(\nu,\rho_L(A))\le h\,2^{M}/\lvert A\rvert .$$

*証明.* (0) 同じラベル・同じ区間を持つ祖先・子孫の組は単位規則の閉路なので、上の部分木を下の部分木に置き換えて除く。産出語は変わらず、高さは増えない。以後このような組は無い。二分規則は区間を真に分割するので、同ラベルの祖先・子孫の区間長は真に減る。

(1) 区間が $R$ に含まれる節点を内部節点、親が内部でない内部節点を極大と呼ぶ。極大節点の親は $R$ の境界をまたぎ、親一つにつき内部の子は高々一つである。またぐ親は、高さ $h$ の部分木内の境界位置への二本の道の上にあるので、極大節点は高々 $2h$ 個（部分木の根が $R$ に含まれるなら1個）。

(2) 内部の道上で注釈が重複する場合：上側の節点の部分木の高さが最小になるように組 $(U,U')$ を選ぶ。$U$ の部分木の高さが $M+1$ を超えると、$U$ より下に重複組ができて最小性に反する。よって $\lvert I_U\rvert\le2^M$ で、補題6から $\rho\le(2^M-1)/\lvert A\rvert$。

(3) 重複が無い場合：内部節点の部分木の高さは $\le M$、産出長は $\le2^{M-1}$。(1) から $\nu\lvert A\rvert\le2h\cdot2^{M-1}$。∎

目標の多項式評価 $O((N^2P^2)^\ell)$ との差は、定理B1が $\tau$ を全く使っていない点にある。§3 の族が示すとおり、$\tau$ を使わない評価は本質的に指数型以上である（その族では $\nu=\tau^{\ell}$ かつ $N=O(\ell\log\tau)$）。

## 3. 下界族（証明済み＋有限検査）

**構成.** $k\ge1$、$\lambda=2^{\mathsf s}$。$\Sigma_k=\{a,b_1,\dots,b_{k-1}\}$、$S_k=\{0<1<\dots<k-1\}$ に積 $xy=\max(x,y)$、$s(a)=0$、$s(b_j)=j$。重み $\varphi(a)=1$、$\varphi(b_j)=\lambda^j$。
$$Y_0=\{a\},\quad Y_j=\{b_j\}\cup Y_{j-1}^{\lambda}\ (1\le j\le k-1),\quad L_{k,\lambda}=Y_{k-1}^{\lambda}.$$
文法：$E_0\to a$、$E_t\to E_{t-1}E_{t-1}$（$1\le t\le\mathsf s$）；$Z_j\to b_j\mid W^{(j-1)}_{\mathsf s}$（$W^{(0)}_{\mathsf s}:=E_{\mathsf s}$）；$W^{(j)}_0\to Z_j$、$W^{(j)}_t\to W^{(j)}_{t-1}W^{(j)}_{t-1}$。開始記号 $W^{(k-1)}_{\mathsf s}$。
$L_G(W_t)=L_G(W_{t-1})^2$ から $L_G(Z_j)=Y_j$、$L(G)=L_{k,\lambda}$。全記号・全規則は有用。

**パラメータ.** $N=(\mathsf s+1)+(k-1)(\mathsf s+2)$、$\tau=\lambda$（$E_t,W^{(j)}_t$ の最短産出長は $2^t$、$Z_j$ は1）。全 $a$ の語 $a^{\lambda^k}\in L$ の導出木の高さは $h=k(\mathsf s+1)+k-1$。$A=a$、$e=0$ は冪等。$i(x)=k-x$ なので $\ell=k$。

**補題LB1（特徴付け）.** $w\in L_{k,\lambda}$ ⇔ $\varphi(w)=\lambda^k$ かつ、各 $b_j$ の出現について、その直前までの接頭辞の重みが $\lambda^j$ の倍数。
*証明.* (⇒) 構成から明らか。(⇐) $b_i$（$i\le k-1$）は $\lambda^i$ に整列した区間 $[W,W+\lambda^i)$ を占めるので、$\lambda^{k-1}$ の倍数を内部に含まない。よって $w$ は重み $\lambda^{k-1}$ の整列した $\lambda$ 個の塊に切れる。重み $\lambda^j$ の整列語は、$b_j$ を含めば $b_j$ そのもので、含まなければ同様に $\lambda$ 個に切れる。帰納法で $Y_j$ に属する。∎

**補題LB2（一穴代入可能性）.** $L_{k,\lambda}$ は $s$ に関して一穴代入可能である。
*証明.* $u$ の型を $j$ とする。$\mathrm{Adm}(u)$ を、$u$ 内の各 $b_i$（オフセット重み $o$）について $W+o\equiv0\pmod{\lambda^i}$ を満たす $W\ge0$ の集合とする。補題LB1より
$puq\in L$ ⇔（$p$ 自身の出現が整列）∧ $\varphi(p)\in\mathrm{Adm}(u)$ ∧（$q$ の出現が位置 $\varphi(p)+\varphi(u)$ から整列）∧ $\varphi(p)+\varphi(u)+\varphi(q)=\lambda^k$。
よって $\mathcal D(u)$ は $(\mathrm{Adm}(u),\varphi(u))$ で決まる。
$j\ge1$ のとき、$b_j$ の一つの出現が $\mathrm{Adm}(u)$ を $\lambda^j$ を法とする一つの剰余類に制限する。他の $b_i$（$i\le j$）の条件は $W\bmod\lambda^j$ だけに依存するので、その類の上で恒真か恒偽である。よって $\mathrm{Adm}(u)$ は空か、一つの剰余類全体。
同型の $u,v$ が文脈 $(p_0,q_0)$ を共有すれば、$\varphi(u)=\varphi(v)$ で、$\mathrm{Adm}(u),\mathrm{Adm}(v)$ はともに $\varphi(p_0)$ を含む剰余類なので一致する。したがって $\mathcal D(u)=\mathcal D(v)$。
$j=0$（$a$ の冪）では、文脈共有から長さが一致し $u=v$。∎

**定理LB.** 上の族で $\rho_L(a)=\infty$、$\nu=\lambda^k$。よって
$$\min(\nu,\rho)=\tau^{\ell},\qquad N,h=\Theta(\ell\log\tau).$$
また実現型 $(W^{(k-1)}_{\mathsf s},0)$ の最短の分布代表の長さは $\lambda^k=\tau^k$（型0の代表は $a$ の冪で、文脈 $(\varepsilon,\varepsilon)$ を持つので $L$ に属し、$a^{\lambda^k}$ に限る）。
*証明.* $a^m$ どうしは文脈を共有しない（重みが合わない）ので $a\not\equiv a^{1+d}$。残りは上記。∎

**系.**
1. 目標B：$C_{s,A}\,\mathrm{poly}(N,h)\,\tau^{\beta}$ の形の上界は、$\beta\ge\ell$ を必要とする。主張の $(N^2P^2)^\ell$ は $\tau^{2\ell}$ を含むので矛盾しない。$\tau^\ell$ と $\tau^{2\ell}$ の間は未決着。
2. 目標A：$\mathrm F_s$ を外すと偽。$k\ge4$ では代表長 $\tau^k$ が $O_s(N^4\tau^3)$ を超える（$N=O(\log\tau)$）。実際、$k\ge3$ では $\mathrm F_s$ が型1で破れる（$b_1$ と $ab_1$ は可換でない）。
3. 目標A：$k=2$ では $\mathrm F_s$ が成り立ち（$K=\{1\}$、$K$ 外の冪等元は0のみで、型0の語は $a^+$）、代表長は $\tau^2$。したがって $\mathrm F_s$ のもとでも $O_s(N^{c}\tau^{\beta})$ 型の評価には $\beta\ge2$ が要る。主張の $\tau^3$ との間は未決着。

**有限検査.** `checks/check_layered_family.py` で $(k,\lambda)=(2,2),(2,4),(2,8),(3,2),(3,3),(4,2)$ を確認した。文法の言語が $L_{k,\lambda}$ と一致すること、全因子対で代入可能性の違反が0件であること、$\rho=\infty$、型0の最短代表長が $\lambda^k$ であることを数え上げた（$(3,3)$ は言語の定義からのみ確認。$\lambda=3$ は2冪でないため）。全称の証明は補題LB1・LB2である。

## 4. 目標A

**補題A1（$\mathrm F_s$ の構造，証明済み）.** $e\notin K$ を冪等元とする。$\mathrm F_s$ のもとで、ある原始語 $r_e$（$\lvert r_e\rvert=O_s(1)$）について $s^{-1}(e)\subseteq r_e^+$。さらに $s(x)^\omega=e$ となる任意の語 $x$ は $r_e^+$ に属する。
*証明.* 可換な二語は同じ原始根の冪である（Lyndon–Schützenberger）。固定した $u_0\in s^{-1}(e)$ の原始根を $r_e$ とすると、どの $v\in s^{-1}(e)$ も $u_0$ と可換なので根は $r_e$。$x^\omega\in s^{-1}(e)$ と $\mathrm{root}(x^\omega)=\mathrm{root}(x)$ から後半が従う。∎
（出典：Lyndon–Schützenberger の定理。Lothaire, *Combinatorics on Words*, Prop. 1.3.2 とされるが、本試行では原典の番号を未確認。）

帰結：ポンピング用の繰り返し語 $x$ の冪等冪が $K$ の外にあれば、$x$ は有限個の固定語 $r_e$ の冪に限られる。

**命題A2（証明済み，指数型の基準評価）.** 任意の実現型 $(X,a)$ は長さ $\le2^{N\lvert S\rvert-1}$ の産出語を持ち、それは分布代表である。
*証明.* 節点に（ラベル，産出語の型）を付ける。$(X,a)$ の導出木のうち節点数最小のものを取る。道の上に同じ対 $(Y,b)$ が二度現れれば、上の部分木を下の部分木に替えると、型 $a$ を保つより小さい木が得られて矛盾する。よって高さ $\le N\lvert S\rvert$。∎

**目標Aの状態：未証明。** 補題A1と §3 系2・3 が、$\mathrm F_s$ がどこで効くべきかを示している。層状族で長さが伸びるのは、$K$ 外の冪等型（$1,\dots,k-2$）に多文字の語が入る層である。

## 5. 未解決（最小の障害）

**(B-step)** 定理B1の証明で指数が出るのは、内部節点の注釈が「長さを決める直線プログラム」として振る舞えるからである（補題6′で、$\rho$ が大きいと同じ注釈の内部節点の長さは一致する）。必要なのは、各ラベルの最短産出（長さ $\le\tau$，型は任意）を使って、この直線プログラムの深さ方向の増大を型の層ごとに抑える次の命題である。

内部節点 $U$（ラベル $Y$）に対して
$$\iota(U)=\max\{\,i(s(w)) : w\in L_G(Y),\ \lvert w\rvert\le\tau\,\},\qquad c(U)=\bigl|\{r : r=i(x)\ (x\in S),\ \iota(U)\le r\le i(e)\}\bigr|$$
とおく。

> 作業仮説（未証明・反例未検討）：ある $C=C_{s,A}$ があり、$\rho>(CN^2P^2)^\ell$ ならば、すべての内部節点 $U$ について $\lvert I_U\rvert\le\lvert A\rvert\,(C N^2P^2)^{c(U)}$。

これが成り立てば、§2 (1) と合わせて $\min(\nu,\rho)\le2h\,(CN^2P^2)^\ell$ となり、目標Bが因子 $h$ の違いを除いて得られる。層状族（全 $a$ の木）では、$W^{(j)}_t$（$t\ge1$）は $\iota=k-j$、$c=j+1$ で産出長 $\le\lambda^{j+1}=\tau^{c}$、$Z_j$ は $\iota=k-j+1$、$c=j$ で産出長 $\lambda^{j}=\tau^{c}$、$E_t$ は $c=1$ で産出長 $\le\tau$ であり、仮説と整合する（一層あたりの増大は $\tau$ 倍で、仮説が許す $N^2P^2$ 倍より小さい）。

**(A-step)** $\mathrm F_s$ のもとで、型が $K$ に入る部分木の代表を $O(N^{c}\tau^{c'})$ に縮める補題が必要である。完全単純半群 $K$ では $(by)^\omega b=b$ が成り立つが、これを導出木上の置換に変える方法は得られていない。
