# 論文11 重い証明の圧縮とエレガント化の模索（基準 eacee03）

## 0. 要約

全11件の検討を完了。最優先は **No. 2 と No. 6**。積文法を二段から一段に落とし、一般の因子化森を、同型接頭辞に基づく貪欲分割へ置き換えられる。証拠上界は同じ \(d_s\) で \(O(\Gamma^{4d_s+4})\) から \(O(\Gamma^{3d_s+4})\) に改善する。証明の読みやすさと長さでは **No. 1** の効果が最大。全案の一時組込みは英文 **29 → 25頁**。

| No. | 推奨判断 | 局所の頁数差（比例換算） |
|---|---|---:|
| 1 | 採用推奨。正の指数の受理を純粋文字そのものの分布周期に還元。 | −2.05 |
| 2 | 最優先。出口状態からリテラル末尾を復元し、文法積を一段削除。 | −0.83 |
| 3 | 採用推奨。切断を左右でなくトークンの内外で分類。 | −0.55 |
| 4 | 採用推奨。共通接頭辞と完全タスクを一括処理。 | −0.17 |
| 5 | 採用推奨。等長ブロックで衝突を強制。固定3文字の強化は別案。 | −0.21 |
| 6 | 最優先。高々 \(2|\mathsf S|+1\) 片の貪欲分割で因子化森を除去。 | −0.05 |
| 7 | 採用推奨。Rees 行上の左作用で区間交換を一本化。 | −0.17 |
| 8 | 採用推奨。標本到着後の再構成は高々二回。 | −0.05 |
| 9 | 強化優先なら採用。非初期ラベルの観測を親規則で兼用。 | ＋0.03 |
| 10 | 強化優先なら採用。非可換な二語の長さを各 \(2|\mathsf S|\) 以下に。 | ＋0.06 |
| 11 | 採用推奨。負方向を共通の下界で処理し、正方向を一列に整理。 | −0.12 |

## 1. 方法

基準は `eacee0372dcfb5fff1fe4a8bb059c9fffde506c8`。本文・指定された二つの引継ぎ記録を確認。空白を除いた TeX 文字数を入力展開後の同じ基準分母により 29 頁へ比例換算し、合成案については英文 TeX を別ディレクトリで実測した。数学的な検証は各項の (e) 、有限の回帰検査は (i) に分けた。証明の置換に新たな外部定理は必要としない。

一次資料として [Kufleitner の著者稿 §2](https://arxiv.org/pdf/0710.5130) の因子化木・高さの数え方を照合した。No. 6 はその結果を使わない証明である。[Fleischer–Jack §4、特に Lemmas 4.2–4.3](https://arxiv.org/pdf/1811.00060) は対の合流を使うが、No. 5 で必要な文字ラベル付き帰還の分岐とは異なり、その定理の引用で置き換えていない。[Pasti ほか (2023), Theorem 1・Lemma 1](https://aclanthology.org/2023.eacl-main.52/) の構成は ε 辺を含むオートマトンとの積の参考になるが、No. 2 で要るのは出力をもつ読取り機の端状態ごとの意味と普通厚み。短い自前の証明を残した。一次本文を確保できなかった資料を新しい証明の根拠にしていない。

## 2. エントリー別

### No. 1 Lemma 5.3: 同じ文字の繰り返しの短縮

#### (a) 現状の構造

付録 B の Claim 1 は三段の印で同じ置換語 \(\Psi\) の適用箇所を確保する。Claim 2 は交換から受理を剰余に還元。Claim 3 は群内の相殺で遠い二箇所を短い符号にする。Claims 4–5 は尺度ごとの符号で全順列を受理させ、Claim 6 は二分導出の交換で尺度数を抑える。必要なのは型付き代入可能性、最小イデアルの局所群、および二分木の数え上げ。因子化森はこの補題には不要。

#### (b) 本質

一つの文脈での受理を、すべての文脈に共通の周期に昇格させる部分が核心。既存証明のように一度 \(z\) の周期を分類して \(a\) に戻す必要はない。正の指数だけなら、共通の接頭辞・接尾辞を移すだけで \(a\) 自身の周期が分かる。多尺度の交換は依然、周期の大きさを制御するために必要。

#### (c) 模索した候補（不採用を含む）

1. **採用:** 最初から \(a\) 自身の周期だけを追う。\(\nu\le2\nu_0\) なら早期終了し、残りでは最左の置換位置の右に二つ以上の位置を残して、後段の判定は \(V>\delta_0\) に限る。すべてのコード値は \(\delta_0\) より大きい。
2. **不採用:** unary CFG の正則性だけから周期・閾値を多項式評価。\(X_0\to a,\ X_i\to X_{i-1}X_{i-1}\mid c\) は厚み 1 なのに \(L(X_n)\cap a^+=\{a^{2^n}\}\)。長さ \(0,\ldots,2^n\) の接頭辞は補完で相互に区別できる。したがって一般の unary 抽出だけでは足りない。この例は補題の全仮定への反例ではない。
3. **不採用:** 一番短い位置差だけを硬貨にする。必要な値 \(V_*\) が指数的なときは指数個の硬貨を要しうる。多尺度の議論はこれを防ぐ。
4. **反例付きで不採用:** 型の吸収を確認せず、指数ゼロにも \(a\) の周期を使う。\(L=a^+b\) をその認識 DFA の変換で型付けすると代入可能であり \(a\sim a^2\) だが、\(b\) は不受理で \(ab\) は受理。この例では両者の型が異なる。実際の符号では \(ek=k\) を使えばゼロの場合も処理できるが、正の指数だけで全ての応用を覆えるため、追加の場合分けは不要。

#### (d) 推奨案（LaTeX）

補題文は変更せず、付録 B の証明を置き換える。ここでの \(t\) は木の数え上げにだけ用いる局所的な長さの上限。

```latex
\begin{proof}
For each label admitting a pure yield, choose a shortest pure parse,
minimizing nodes among ties and fixing the choices by label. The
minimizing pair (length, node count) decreases on descent, so such
choices are consistent and no path repeats a label. Set
\(\Gamma_0=N+\bar\tau+2\).

\paragraph{Repeatable positions.}
At each of three levels, mark the minimal subtrees satisfying a condition
inherited by ancestors. If a mark has yield length at most \(2t\)
and a subtree with no mark has length at most \(t\), a subtree with
\(j>0\) marks has length at most \(j(N+2)t\). Indeed the union of
paths to these marks has at most \(jN\) nodes; at most one child
leaves the union per strict ancestor, and the marks are disjoint.

First mark lengths greater than \(\bar\tau\). Each mark has length
in \([2,2\bar\tau]\) and has a nonpure ordinary shortest alternative:
a pure alternative contradicts minimality. Next mark subtrees
containing at least \(2q_{\mathsf S}+1\) first-level marks. The
children have length at most \(\tau_1=(2q_{\mathsf S}+1)(N+2)\bar\tau\).
Use the nonpure alternatives at marks \(2,4,\ldots,2q_{\mathsf S}\)
from left to right. The intervening marks each leave at least two
\(a\)'s, so the resulting word starts and ends in \(a\) and contains
\(q_{\mathsf S}\) disjoint nonpure factors \(axa\). Its type \(k'\)
belongs to \(K\) and satisfies \(ek'=k'e=k'\).

Put \(r_{\mathsf S}=|\mathsf S|!\). Finally mark subtrees with at least
\((r_{\mathsf S}-1)N+1\) second-level marks. The count gives length at most
\(\tau_2=((r_{\mathsf S}-1)N+1)(N+2)\tau_1\) in a subtree with no third-level
mark, and at most \(2\tau_2\) at a third-level mark. At \(r_{\mathsf S}\)
second-level marks of one label within a third-level mark, put the
same alternative just constructed. Pure intervening pieces act
as \(e\), so the type \(k=(k')^{r_{\mathsf S}}\) is idempotent, since \(k'\) belongs
to a maximal subgroup of \(K\). Also \(ek=ke=k\). No replacement
increases length; for each third-level label the consistent pure
parse therefore admits a common alternative \(\Psi\) of length at
most \(2\tau_2\).

Let \(\nu\) be the pure length at the given label and
\(\nu_0=N(N+2)\tau_2\). If \(\nu\le2\nu_0\), use this pure yield.
Otherwise the count gives \(m\ge\nu/\nu_0\) disjoint third-level
occurrences of one label. Let \(\pi_1<\cdots<\pi_m\) be their starts
(from zero), \(\ell\) their common pure length, \(\delta_0\) their least
positive start distance, and \(\gamma\) the gcd of all distances.
Thus \(g=\delta_0-\ell\ge0\) and
\(\delta_0\le(\nu-1)/(m-1)<2\nu_0\).

\paragraph{Acceptance at positive exponents.}
Call \(d>0\) witnessed if \(\Psi a^d,a^d\Psi\) share a context.
Their types are both \(k\), so they are equivalent. Replacing
one or the other of two occurrences witnesses every start
distance. For witnessed \(d>d'\), in a context of \(\Psi a^d\)
commute \(\Psi\) by \(d'\) and by \(d\); moving the common
\(a^{d'}\) into the exterior witnesses \(d-d'\). Hence the
Euclidean algorithm witnesses \(\gamma\). At a minimum-distance
pair replacing both occurrences or only the first witnesses
\(\Psi a^g\Psi\sim\Psi a^{\delta_0}\), by \(k^2=k\).
Put \(z=\Psi a^g\); then
\[
 za^\gamma\sim a^\gamma z,\qquad z^2\sim a^{\delta_0}z.
\]
In a reaching context of length at most \(N\bar\tau\) (a simple
label path with shortest siblings), replace the leftmost selected occurrence. Its surrounding pure lengths
\(\ell_-,\ell_+\) give \(a^{\ell_-}za^{\ell_+-g}\).
Writing \(\alpha_-,\alpha_+\) for the residues of
\(\ell_-,\ell_+-g\) modulo \(\gamma\), commute the full multiples
of \(\gamma\) to the left of \(z\) and move the residues into the
exterior. The resulting context accepts \(a^{V_*-\delta_0}z\),
where \(V_*=\nu-\alpha_- -\alpha_+\) is divisible by \(\gamma\)
and \(\nu-2\gamma<V_*\le\nu\). The two later starts give \(\ell_+\ge2\delta_0\), so \(\ell_+-g\ge\delta_0+\ell>\gamma\) and \(V_*>\delta_0\).

The periods \(d\ge0\) with \(a\sim a^{1+d}\) are closed under
addition by congruence and under positive difference: for periods
\(d>d'\), a context of \(a\) accepts both powers, and moving
\(a^{d'}\) into the exterior witnesses \(a,a^{1+d-d'}\), of type \(e\).
Thus there is either no positive period or all positive periods are
multiples of the least one \(\rho\). A context accepting \(a^iz,a^jz\)
for \(1\le i<j\) witnesses period \(j-i\) by moving \(a^{i-1}\)
and \(z\) into the exterior. Conversely a period relates any two
positive exponents of that difference by congruence. Hence for
\(V>\delta_0\) divisible by \(\gamma\), the constructed context
accepts \(a^{V-\delta_0}z\) exactly for \(V\equiv V_*\pmod Q\),
where \(Q=\operatorname{lcm}(\gamma,\rho)\); if there is no
positive period, put \(Q=\infty\) and require equality.

\paragraph{Short codes.}
Put \(\theta=|k\mathsf Sk|\). From any \(\theta+2\) selected starts
install \(\Psi\) at all of them. In each intervening gap, replace
maximal subtrees wholly inside the gap by ordinary shortest yields.
Each hangs from one of the two paths to the bounding occurrences,
so the shortened gap \(y\) has length at most \(2N\bar\tau\).
The \(\theta+1\) new contributions \(k\widehat s(y)k\) lie in
the group \(k\mathsf Sk\) with identity \(k\). Two of their
\(\theta+2\) prefix products agree; hence the intervening nonempty
interval of changes has product \(k\). Changing only those gaps or
leaving them pure supplies two equivalent factors: they have
type \(k\) and the same exterior. Append \(a^g\) and collapse the
pure side by the identities for \(z\). Each pure gap \(j\ge g\)
has \(\gamma\mid j-g\) and adds \(j-g+\delta_0=j+\ell\)
to the exponent. The resulting short factor with \(a^g\) appended
is equivalent to \(a^{\delta_{\mathrm c}}z\), with \(\delta_{\mathrm c}>0\)
the distance between the bounding starts. Call the short word a
code of value \(\delta_{\mathrm c}+\delta_0\) and length at most
\(\ell_z=(\theta+2)|\Psi|+2(\theta+1)N\bar\tau+g\).
The identities for \(z\) give \(a^{V-\delta_0}z\) for any
concatenation of codes and blocks of \(a\)'s of lengths divisible by
\(\gamma\), where \(V\) is their total value (a pure block contributes
its length) and at least one code is present. Thus \(V>\delta_0\).

\paragraph{Scales and exchanges.}
Let \(\Lambda=\min(V_*,Q)\), \(\beta=4(\theta+2)\),
and \(\eta=\lceil\log_\beta\nu\rceil\). In the radix-\(\beta\) grid on
\([0,\beta^\eta)\), scale \(i\), \(0\le i<\eta\), is available if an
interval of length \(\beta^{i+1}\) has \(2\theta+3\) or more
children of length \(\beta^i\) containing starts. Taking a start
from every other occupied child gives \(\theta+2\) starts separated
by at least \(\beta^i\). The preceding construction gives value
\(\beta^i+\delta_0\le V_i<\beta^{i+1}+\delta_0\).
At each of the \(E\) unavailable levels occupied paths branch at
most \(\beta/2\) ways. Thus
\(m\le\beta^\eta 2^{-E}\le\beta\nu 2^{-E}\)
and \(E\le\log_2(\beta\nu_0)\).

Among available scales with \(\beta^i\ge\delta_0\) and
\(\beta^{i+1}+\delta_0\le\Lambda/4\), take the larger parity
class of size \(\mu\). Its values increase by at least the factor
\(\beta/2\), so each exceeds the sum of its predecessors and their
total \(\widetilde V\) is less than \(\Lambda\). Counting levels
with \(\beta^i\ge\delta_0\) and \(\beta^{i+1}\le\Lambda/8\) gives
\[
 \log_\beta\Lambda\le 2\mu+\log_\beta\delta_0+E+O(1),
\]
also directly true when \(\Lambda<8\delta_0\).

If \(\mu\ge12\), append a common filler of value \(V_*-\widetilde V\)
to every permutation of the selected codes. Construct it by greedy
division by values at all available scales in decreasing order,
followed by a pure block for the remainder. The largest index is at
least \(\eta-1-E\), so the first quotient is at most \(\beta^{E+1}\).
Each later quotient is at most \(\beta^{E+2}+\delta_0\), by the
ratio of consecutively available values, whose indices differ
by at most \(E+1\). The final remainder is divisible by \(\gamma\)
and below \(\beta^{E+1}+\delta_0\), using the smallest available
index, at most \(E\). All these bounds are polynomial in
\(\Gamma_0\) and \(\eta=O(N)\) by the pure parse height. With
the fixed context these are accepted sentences of the same
polynomial literal length \(\ell_{\mathrm{sen}}\).

For each permutation choose a binary parse and mark the starts of
the selected codes. Descend to the child with more marks until
the subtree has at most \(2\mu/3\) marks; it still has more than
\(\mu/3\). Record its label, both absolute endpoints, and the
index and offset of the selected code cut at either end, if any.
There are at most
\(N(\ell_{\mathrm{sen}}+1)^2(\mu\ell_z+2)^2\) records.
Equal records allow exchanging subtrees, reassembling cut codes and
leaving the fixed exterior and filler literal (their absolute
positions are independent of the permutation). The accepted
exchange changes \(V_*\) only by the difference of the two sums of
complete code values. Its magnitude is less than \(\Lambda\le Q\),
so exact acceptance forces zero. The dominance of each selected
value over its predecessors forces equality of the inside index
sets, irrespective of uniqueness of literal decoding.

If the set has \(\mu_1\) indices, its codes occupy consecutive slots.
Only the right cut code can have a counted start without being
complete; hence \(\mu/3-1<\mu_1\le2\mu/3\).
At most \(\mu_1!(\mu-\mu_1+1)!\) permutations share the record,
by the orders inside and outside and the insertion slot. Both
\(\mu_1,\mu-\mu_1\) are at least \(\lfloor\mu/4\rfloor\).
There are at least \(\binom{\mu}{\lfloor\mu/4\rfloor}/(\mu+1)\)
records, exponential in \(\mu\). The polynomial upper bound
gives \(\mu=O(\log\Gamma_0)\), also true for \(\mu<12\). The
scale inequality gives \(\Lambda=\Gamma_0^{O(1)}\).

If \(\Lambda=V_*\), then \(\nu<V_*+2\gamma\) is polynomial.
Otherwise \(\rho\le Q=\Lambda\); reduce the exponent into
\([1,\rho]\) by congruence, preserving type \(e\).
All pure yields at the label already share a reaching context and
type, so the resulting word represents their full distributions.
\end{proof}
```

#### (e) 検証

1. 第一段の短い代替は同じラベルの導出。第二段の交互選択では間の各印に少なくとも二文字あるため、左右に一文字ずつ割り当てられる。第三段の冪は有限完全単純半群の群成分で取るので冪等。\(m\ge\nu/\nu_0\) は根での三段目の個数を \(N\) で割ったもの。
2. 最短距離での型は \(k^2=k=ke\)。\(\ell_+\ge g\) は右に選定位置があるため。左右の残余を除くと \(V_*-\delta_0\) が \(\gamma\) の倍数。右に二つの選定位置があるので \(\ell_+\ge2\delta_0\)。よって右から左に正の \(\gamma\) の倍数を移せる。
3. 正の指数に関する周期判定の必要性は、比較する単位を \(a,a^{1+d}\) に変える操作で成立。十分性には語の合同のみを使用。空の指数には使わない。
4. ギャップは選定した部分木どうしの間なので代替は任意の隣接選定対に適用可能。非可換な場合も接頭積の等式を左から消去するだけでよい。符号の連結を一つにまとめても値は保存され、必ず \(\delta_0\) より大きい。
5. 欠けた桁の数 \(E\) で最大ギャップと余りを同時に抑える。各尺度の代表が \(V_i\) 範囲のどこにあっても、偶奇をそろえた比率と硬貨の商の評価は成立する。
6. 端点が境界なら切断なし。等しい記録はコードの部分文字列の内容と位置を保証し、全コード集合の交換で外の被覆を壊さない。符号の共有部分・語として同じ順列を排除しない。乗法係数 \(\mu-\mu_1+1\) は外側スロットの選択数であり、少なくとも各交換で一つの全コードが残る。付録 C の全べき上界は同じ。

#### (f) 長さ

付録 B の二つの入力の展開が比較対象。空白除外の文字数と29頁比例換算は §3 に集計。一時組込みの実測と推定は区別する。

#### (g) 波及

初期閾値は変えず、\(d_s\) の導出・型依存定数の役割は不変。本文の六 Claim の概観、Appendix C の Claim 参照、和文、記号検査を採用時に同期する。

#### (h) 価値

\(z\) の分布周期と \(a\) の分布周期を二段階で追わない。排除した指数ゼロにはそもそも反例があるため、文脈に対する剰余判定の適用条件も明確になる。

#### (i) 計算による確認

`check_sentinels.py` は二文字二状態の全 DFA と二元型を組み合わせ、代入可能性でフィルタし、正の指数での剰余判定を有限に検査する。指数ゼロの上記例も型の吸収を外した場合の反例として検査する。264 通りの型付き DFA のうち、代入可能で \(a\) が観測される 118 通りに対して 19,734 回の比較が通過。有限検査は証明の代わりではない。

### No. 2 §5.2: ブロック単位の文法

#### (a) 現状の構造

§5.2：一意ブロック、スライスの代入可能性、繰返し短縮の仮定、接尾辞除去用／スライス用の二重積、積の厚み。§5.3 の末段落で \(X_y\) を参照する。

#### (b) 本質

非整列末尾 \(y\) を積の局所的な入出力情報で保全し、積の各ラベルで短い正出力を保証すること。

#### (c) 模索した候補（不採用を含む）

- **採用:** 接尾辞専用積をなくし、元の \(X\) の出口バッファまたは接尾辞読みの進行度で \(y\) を記憶する。
- **不採用:** 有理変換での CFL の閉性だけを引用する。この閉性は個々の積ラベルの意味・厚みを与えない。
- 必ず \(\mathsf{blk}(y)\) から出るとする案にも反例がある。 \(\Delta=3,\ u=\lambda,\ w=aaab,\ v=c\) では \(bc\) が削除接尾辞なので、\(b\) の直前に接尾辞モードに入る必要がある。

#### (d) 推奨案（LaTeX）

§5.2 は最初の三段落（スライスの定義と繰返し短縮の適用）を保ち、\texttt{Suffix removal} 以下を次で置換する。

~~~latex
\paragraph{Block reader and product.}
Use disjoint states \(\mathsf{pre}_i,\mathsf{blk}(b),\mathsf{suf}_j\),
where \(i,j\) count consumed letters of \(u_0,v_0\) and
\(|b|<\Delta\). Prefix and suffix states consume only the next
literal letter and emit nothing. A block state appends the next
input letter to its buffer, emitting the resulting block and
clearing the buffer when its length reaches \(\Delta\).
The only empty moves are from \(\mathsf{pre}_{|u_0|}\) to
\(\mathsf{blk}(\lambda)\) and from \(\mathsf{blk}(\lambda)\) to
\(\mathsf{suf}_0\); neither emits anything. The positive outputs
from \(\mathsf{pre}_0\) to \(\mathsf{suf}_{|v_0|}\) on words of \(L\)
are exactly the slice.

For input \(w\) of length above \(4\Delta\), a run cannot start
in suffix mode or end in prefix mode: either case consumes fewer
than \(\Delta\) letters. At a prefix entry let \(x_{\rm head}\) be the
unread prefix part, and at a block entry let \(b_{\rm in}\) be its
buffer. At a suffix exit let \(x_{\rm tail}\) be the consumed suffix
part, and at a block exit let \(b_{\rm out}\) be its buffer. Put
\(\lambda\) in each inapplicable field. The run test is
\[
 w=x_{\rm head}x x_{\rm tail},\qquad x\in\Sigma^*b_{\rm out},
 \qquad |b_{\rm in}|+|x|-|b_{\rm out}|\equiv0\pmod\Delta .
\]
Indeed the prescribed ends match the literal moves, and splitting
\(b_{\rm in}x\) into whole blocks leaves exactly \(b_{\rm out}\).
In a suffix exit this remainder is empty, so the empty move
is available. Conversely all these conditions follow from a run.
The bounded ends and \(|w|>4\Delta\) ensure a nonempty output.

Use the positive binary form of the grammar. The product label
\((X,\iota,\iota')\) denotes run outputs between the indicated states.
Lift unit rules with the same state pair; lift \(X\to YZ\) to
\((X,\iota,\iota')\to(Y,\iota,\iota'')(Z,\iota'',\iota')\)
for every intermediate state. For a terminal rule take the output of
each run on that letter, allowing empty moves before and after it.
Induction proves the run semantics: split a run at the child
boundary, assigning empty moves there to either child, and in the
other direction concatenate the child runs. Use the whole-run
endpoints at the initial labels. Give binary rules the unit
alternatives obtained by omitting a nullable child, then discard
empty rules and trim. This retains exactly the positive yields.
The number of reader states depends only on the typing, so the
product has a constant-factor size increase.

\paragraph{Thickness of the product.}
Let \(N\) and \(\bar\tau\ge1\) bound the input label count and
ordinary thickness. A nonempty output witnessed on at most
\(4\Delta\) input letters has length at most \(4\Delta\).
On a longer witness mark \(m_0=4\Delta+1\) positions, including
the whole head and \(b_{\rm out}x_{\rm tail}\).
Minimize the input length and then the number of nodes for
derivations of its label retaining the marks, the literal ends
and the original length modulo \(\Delta\).

The mark sets on a path are nested. A repeated triple of
label, mark set and length residue would allow replacement of the
upper subtree by the lower. This keeps the marks and the literal
ends, and improves the minimum without changing the residue.
Thus each path has at most \(N\Delta(m_0+1)\) nodes.
At any depth at most \(m_0\) subtrees bear marks. If \(\Delta\)
unmarked subtrees there have length greater than \(\bar\tau\),
their prospective shortenings to ordinary shortest yields give
\(\Delta\) positive savings. Two of the \(\Delta+1\) prefix sums
agree modulo \(\Delta\). Applying the intervening replacements
strictly shortens the input while preserving its ends and residue.
Thus at most \(m_0+\Delta-1\) subtrees per depth exceed
\(\bar\tau\). The maximal subtrees of length at most \(\bar\tau\)
partition the input; each is the root or a child of an overlong
subtree. This gives the bound
\[
 [1+2N\Delta(m_0+1)(m_0+\Delta-1)]\bar\tau .
\]
All marks remain, so the long-input state test still gives a
nonempty output of at most this length. The bound covers the
short-input case as well.
~~~

§5.3 の最後の段落を次に置換する（No. 6 とは対象範囲を分離）。

~~~latex
For a reaching occurrence \(uwv\), split \(w=w'y\) with
\(|w'|\) divisible by \(\Delta\) and \(|y|<\Delta\). If \(w'\) is
empty no shortening is needed. Otherwise let \(u_0\) be the
prefix of \(u\) of length \(|u|\bmod\Delta\), and \(v_0\) the
suffix of \(yv\) of length \(|yv|\bmod\Delta\).
Enter the occurrence in \(\mathsf{blk}(\lambda)\). If
\(|yv|\ge\Delta\), then \(v_0\) lies within \(v\), and the exit is
\(\mathsf{blk}(y)\). If \(|yv|<\Delta\), then \(v_0=yv\):
switch to suffix mode after \(w'\) and exit in
\(\mathsf{suf}_{|y|}\). The empty move at the right boundary
can be assigned to the occurrence when \(y=\lambda\).
In both cases the output of the occurrence is exactly the
block sequence of \(w'\). Its type is outside \(K\) since \(w\)
has outside type.

Replace this output by a short yield of the same type at the
indicated product label. Lemma~\ref{lem:augment} keeps the
result accepted in the same slice context. The restored right
part spells \(yv\), either by processing \(v\) with the stored
buffer \(y\) and restoring \(v_0\), or by restoring \(v_0=yv\).
The restored left part spells \(u\). Thus the new output
followed by \(y\) spells a short factor accepted in \((u,v)\)
and of the same type as \(w\), giving the same distribution.
~~~

#### (e) 検証

1. モードが戻らないため長い入力で除外する二種類の端は正確。出口バッファを文字列条件と合同の双方から特定する。接尾辞への遷移には終了バッファ空が必要で、式はこれを落とさない。
2. 積ラベルの帰納で二分・単項・終端規則を全て処理。端に割り振った空遷移も終端規則への分配により再現可能。空出力ラベルの消去は正出力を変えない。
3. 最短導出の縮約は印のある端を保存する。幅の短縮は同一深さの互いに素な領域で行い、正の節約量の和だけ短縮するので干渉しない。最後に端状態の条件を再適用する。
4. \(|yv|\ge\Delta\) なら \(|yv|- (|yv|\bmod\Delta)\ge\Delta>|y|\)、ゆえに削除する \(v_0\) は全て \(v\) の側。そうでない場合は \(v_0=yv\) なので接尾辞側で \(y\) を読めばよい。
5. 拡張積文法の短いリテラルに旧入力文法の導出があるとは仮定しない。必要なのはスライスで同じ外側から受理されることだけで、元の文字列の型と共有文脈に戻して分布同値を得る。

#### (f) 長さ

比較対象は §5.2 と §5.3 の復帰段落の合計。変更範囲は 7,579 → 4,526 非空白文字、同じ分母 106,210 文字で約 0.83 頁短縮。変更しない冒頭三段落を含めると約 2.52 → 1.69 頁。コンパイル未実施。

#### (g) 波及

付録 C: 正規化直後 \(N=O(\Gamma)\), \(\bar\tau=O(\Gamma^2)\)、積は一度なのでスライスの \(\Gamma_0=O(\Gamma^3)\)。No. 1 の \(d_s\) を維持する場合、外側と内部の高さ要因を各 \(O(\Gamma)\) 残して代表元 \(O(\Gamma^{3d_s+2})\)、証拠 \(O(\Gamma^{3d_s+4})\)。日本語版では接尾辞分割の削除と出口二分岐を同期。記号検査では削除した \(X_y,\Delta'\) のためだけの規則があれば外し、バッファ \(b\) を保持。

#### (h) 価値

積の個数と多項式の次数がともに減る。短縮前の積ラベルの導出と短縮後の文字列の受理を分けて示し、どこまで旧文法で生成する必要があるかも明確になる。

#### (i) 計算による確認

`check_slices.py` で二文字字母・ブロック長 1–4、合計長 8 以下の 39,906 個の $u,w,v$ 分解（ブロック出口 22,364、接尾辞出口 17,542）を全列挙し、各二種の置換の出力と復元が一致。別に固定シードの入力に対し長入力の状態対 164,512 件で、実際の非決定的 run と端の受理テストが一致。厚みは有限検査でなく上記証明に依る。

### No. 3 Theorem 4.2: 固定アルファベットの下界

#### (a) 現状の構造

非可換な同型の名前から Fine–Wilf を使って原始な (A) とその回転 (B) を作る → 冪等元 (k) の名前を得る → 等長符号に同期核と二つのタグを置く → 共有文脈で因子を比較し、別の出現に交換を移送する → 出力型による一語削除と証拠下界。同期核を除くと、切断を扱う議論のほとんどは「トークンの入った側がブロックの種類を決める」という事実に帰着する。

#### (b) 本質

同期と境界での一意決定は別の性質。同期が要るのは**同じ因子の別の出現**で位相を復元するときで、共有外側にある二つの因子の位相は初めから決まっている。同じ投影が得られた場合は、長さと各ブロックの種類が決まるため交換不要。異なる投影が得られた場合は Lemma 4.1 により両方とも二つ以上のトークンを含み、初めて同期を使う。

#### (c) 模索した候補（不採用を含む）

1. **境界ブロックをトークンの属する側で分類する（採用）**。左右で書かれていた四つの非整列ケースは、外側が所有する場合と因子が所有する場合の二つ。同じブロックを両端が切るケースは、投影一致の証明に含める。投影不一致の場合には二トークンがこのケースを排除する。
2. **符号語単位の comma-free 性だけを引用する（不採用）**。全符号語の出現位相が決まるだけでは、二トークンを含む因子が完全な符号語を一つも含まない場合を扱えない。例えば連続する二ブロックで最初のトークンから二番目のトークンまでの閉区間は二トークンを含むが、両ブロックとも部分的。現行符号の指定核を使えば十分で、外部の一般定理は不要。
3. **左右どちらか一方のタグをなくす（不採用）**。最初のタグだけでは、左切断からトークンを含んで始まる接尾片が型 (e) の二種類のブロックを区別できない（両方の中身が (A^t)）。同期だけでは任意の切断での再構成を保証しない。

#### (d) 推奨案（LaTeX）

```latex
\begin{proof}
Choose noncommuting \(w_1,w_2\in s^{-1}(e)\) and an integer \(\ell\) with
\(\ell|w_1|\ge |w_2|+2|w_1|\). Set \(A=w_1^\ell w_2\),
\(B=w_2w_1^\ell\) and \(d=|A|=|B|\). Both have type \(e\).
If \(A\) had a proper root of length \(d'\le d/2\), the prefix
\(w_1^\ell\) would have period \(d'\) and length at least \(|w_1|+d'\).
Comparing position \(j\) with \(j+d'\) for \(0\le j<|w_1|\) shows
that \(w_1\) is invariant under adding \(d'\) modulo \(|w_1|\).
Thus this prefix repeats a word of length \(\gcd(|w_1|,d')\).
Both \(w_1\) and the root, being prefixes of lengths divisible by that
period, would be powers of the same word; then so would \(w_2\), on
deleting the prefix \(w_1^\ell\) of \(A\). Thus \(A\) is primitive,
and its nontrivial rotation \(B\) is different.

By Lemma~\ref{lem:bad} choose an idempotent \(k\in K\) with
\(ek=ke=k\) and a positive name \(\Xi\) of \(k\). With \(t=|\Xi|\)
and \(r=t+8\), encode each logical letter \(\sigma\) as \(C_\sigma\):
\[
 \begin{aligned}
 M&=BA^rB,&
 (P_{\llf},P_{\lb},P_{\lc})&=(AA,AB,BA),\\
 C_\sigma&=MP_\sigma J_\sigma P_\sigma,&
 (J_{\llf},J_{\lb},J_{\lc})&=(A^t,A^t,\Xi^d).
\end{aligned}
\]
Their common length is \(\kappa=(r+6+t)d\), and their types are
\(e,e,k\), respectively. Place a token at offset \(\kappa_0=|M|+2d\),
the first position of \(J_\sigma\). Each token carries the logical letter
\(\sigma\). A block prefix or suffix containing its token identifies the
block, since it includes, respectively, the first or second tag
\(P_\sigma\).

\emph{Synchronization.}
In any concatenation of the blocks, every occurrence of \(A^r\) is a
designated core of \(M\). An overlap of at least \(d\) letters with
a designated core compares two rotations of \(A\) on a length-\(d\)
window. Hence the phases agree by primitivity. A nonzero displacement
is then at least \(d\) in absolute value and includes the entire adjacent
\(B\) at that end as an \(A\)-block, a contradiction. If every overlap
has length less than \(d\), the occurrence fits in a single gap or end
gap, with at most \(d-1\) letters of each neighboring core. Its length
is at most \((t+6)d+2(d-1)<rd\), again impossible. A factor with
two tokens contains the core immediately before the second token;
in any other occurrence that core is designated at the same offset,
fixing the factor's phase. Its token list is then invariant: a token
in a whole block is known, and any remaining token is in a boundary
prefix or suffix containing that token. In this case the two cuts
cannot be in the same block.

\emph{Exteriors and lengths.}
Suppose \(uxv\) and \(uyv\) are coded words. The cuts have common
residues \(\alpha_1=|u|\bmod\kappa\) and
\(\alpha_2=-|v|\bmod\kappa\). Thus the token lists of the fixed
exteriors agree, since every block fragment of an exterior containing
a token identifies its block. More precisely, the number of tokens
before a cut \(\pi\) is
\(\lceil(\pi-\kappa_0)/\kappa\rceil\). A factor
\([\pi_1,\pi_2)\) containing \(m\) tokens therefore has length
\[
 m\kappa+\alpha_2-\alpha_1
 -\kappa\bigl([\alpha_2>\kappa_0]-[\alpha_1>\kappa_0]\bigr).
\]
The brackets are indicators; the left cut includes its token and the
right cut excludes its token if the cut is at \(\kappa_0\).
If \(x,y\) have the same token lists, they have equal length and
aligned intersected blocks. Each such block has its token either in
the factor (identified by the list) or in an exterior (identified
by its prefix or suffix there), even if one block contains both cuts.
Therefore \(x=y\).

\emph{Exchange.}
Let \(uxv,uyv\) encode words in \(W_n\).
Write \(x_{\mathrm{tok}},y_{\mathrm{tok}}\) for the token lists.
Their projected exteriors agree, so the lists have identical partial
actions by Lemma~\ref{lem:word}. If either list is empty or a power of one
letter, the lemma says that they agree, and hence \(x=y\).
Otherwise both contain at least two tokens. In an arbitrary occurrence
\(u'xv'\) in the language, synchronization gives the original cut
residues and token list. Replacing \(x\) by \(y\) thus leaves exterior
alignment unchanged. At each strict cut, consider the fragment on the
side of the token. If this fragment belongs to the exterior, the
corresponding block of \(uxv\) and \(uyv\) has the same identity
because its exterior fragment identifies it. Thus the replacement
does not change the interior fragment at that cut. If it belongs to
the factor, the block of \(u'xv'\) is the same as that of \(uxv\)
because the token-bearing fragment of \(x\) identifies it. Its
complementary exterior fragment is therefore the one used with \(y\)
in \(uyv\). An aligned cut has no split block. The strict cuts concern
distinct blocks because both lists have at least two tokens, so the
two joins produce a valid concatenation. Exterior tokens are unchanged
and the intervening list becomes \(y_{\mathrm{tok}}\), which has the
same partial action from the intervening stack. The new word again
encodes a word in \(W_n\). Interchanging \(x,y\) proves the converse.
Hence the coded language \(L_n\) is untyped substitutable.

\emph{Filter and cost.}
All blocks have type \(e\) or \(k\), with \(k\ne e\) and
\(ek=ke=k^2=k\). Keeping type \(k\) therefore keeps exactly the
encodings with a \(\lc\)-token. For \(n\ge 1\) the result \(L_n^-\)
is nonempty, and the deleted word has length \(\kappa(3\cdot2^n-2)\).
Lemma~\ref{lem:output-fibre} with \(\Pi=\{k\}\) gives
typed substitutability of \(L_n^-\) and forces the deleted word into
every characteristic sample and semantic locking sequence as stated.

For the two targets take starts \(Y_n,Y_n^-\), respectively, with rules
\[
\begin{aligned}
 Y_0&\to C_{\llf},\\
 Y_i&\to C_{\lb}Y_{i-1}Y_{i-1}C_{\lb}\mid C_{\lc}Y_{i-1}C_{\lc}
                                         &&(1\le i\le n),\\
 Y_i^-&\to C_{\lc}Y_{i-1}C_{\lc}            &&(1\le i\le n),\\
 Y_i^-&\to C_{\lb}Y_{i-1}^-Y_{i-1}C_{\lb}\mid C_{\lb}Y_{i-1}Y_{i-1}^-C_{\lb}
                                         &&(2\le i\le n).
\end{aligned}
\]
The rules for \(Y_i^-\) express exactly that a \(\lc\)-token occurs:
the top rule either introduces it or passes the requirement to at
least one child. Each block has length independent of \(n\), so the
grammars have size \(O(n)\). For every usable label at level \(i\),
the all-unary logical word gives a yield of length \(\kappa(2i+1)\);
for \(Y_i^-\) one has \(i>0\), so that yield contains \(\lc\).
Thus ordinary thickness is \(O(n)\) for both grammars.
\end{proof}
```

#### (e) 検証

- Fine–Wilf の必要な特殊場合は引用でなく、剰余類の巡回で示した。対象は (w_1^\ell) のみ。仮定から (|w_1|+d'\le\ell|w_1|) となる。共通周期が (|w_1|,d') の両方を割り、前者と根はいずれも当該接頭辞に収まるので端数が出ない。
- 核は (A^r) の一文字目から数える。隣の核までの空白が ((t+6)d) で、端部ならそれ以下。位相の一致に使う窓はちょうど (d) 文字。長さ (rd) のコピーのずれは同じ長さの核の片端からはみ出し、単位 (d) のずれが隣接する (B) を丸ごと読む。
- トークン個数の天井関数は、切断位置がトークンと一致すればそのトークンを「切断より前」に数えない。これで空因子も境界から境界までの因子も同じ公式になる。ブロックの左片にトークンがない場合は右片にある。二つの切断が同じブロックを割る場合でも、トークンが外にあればその外側の片に対応するタグが含まれる。
- 交換の二分法で比較しているのは別々のペア。外側所有では旧文脈 (uxv,uyv) の同じ外片、内側所有では (uxv,u'xv') の同じ (x) の片。後者の接合相手は旧文脈中の (uyv) が与える。両方の接合点の順番と長さの位相が保存される。部分作用は始域も保存するので、別の出現の開始スタックでも交換を適用できる。
- すべての出力型が (e) または (k) であることと \(e\ne k\) が削除一語を保証する。(n\ge1) を用いて削除後の非空性を確保。下界の量化は任意の作用素・学習者のまま。証拠の個数や計算時間については主張しない。

#### (f) 長さ

空白を除く証明環境：7,450 → 5,436 文字。基準 TeX 総量 106,210 文字に対する29頁比例換算では、約 2.03 → 1.48 頁（差 0.55 頁）。共通の遷移表・補題文は差に含めない。No. 4 と合わせて作業コピーに挿入したときは英語版全体が29→28頁、最終ログに警告・未定義参照・ボックス警告なし。原稿ファイルは変更していない。

#### (g) 波及

No. 4 と組み合わせる場合も Lemma 4.1 の主張自体は変えない。上界・付録 C の次数は無影響。日本語版も境界の「トークン側」で揃える。付録 A の 187、640 は変えず、既存の記号検査が要求する \(\kappa,\kappa_0,\pi_1,\pi_2,[\alpha_2>\kappa_0],w_1,w_2,Y_i,\Pi\) は保持。

#### (h) 価値

任意の切断を「左右」でなく「内外」で整頓したので、査読者は必要な同一性の根拠と比較対象のペアを直接確認できる。この交換部分は均一長・トークン同定・二トークン同期を満たす別の符号にも適用でき、具体的な (A,B) の代数条件から独立している。

#### (i) 計算による確認

`python3 p11_pe_lower_check.py 3`。構造の異なる五つの非可換な名前・マーカーの選択で、全ての4ブロック以下の連結を核について検査する。深さ 0, 1, 2 では全ての異なる物理文の共通接頭・接尾辞から、付録 A の符号は許容される全切断、他の四符号は整列位置・トークンの前後・最大外側を検査し、非自明な因子対 をそれぞれの全出現で両方向に交換する。核の走査600件、非自明な共有切断132,512件、物理的な交換414,792件が全て通過し、付録 A の値も保持した。有限検査であり一般証明の代替ではない。

### No. 4 Lemma 4.1: W_n の因子

#### (a) 現状の構造

遷移表は現在のまま。補題は「始点と終点が同じ二つの経路は、到達可能な全スタック上で同じ部分作用を持つ」という主張と、片方が空語または一文字の冪なら両者の文字列まで同じという主張を持つ。前者を受理による代入に使うには、接尾辞の部分作用の単射性が別に必要。完全タスクの始域を特定できることが、異なる開き方を同じ部分作用とみなす根拠。

#### (b) 本質

有限な決定的・逆決定的オートマトン一般では足りない。決定性も逆決定性も固定した文字ラベルに関する性質であり、**異なる**ラベルの経路の部分作用を同一にしない。ここで効くのは、枝が分かれたらどちらも現在の仕事を終えて同じ尾部へ戻らない限り再合流できないこと、さらにその仕事を完了する語が、到達可能なほかのタスクを誤って完了できないこと。

#### (c) 模索した候補（不採用を含む）

1. **最初の異なる入力まで共通接頭辞を一度に括り出す（採用）**。片方が他方の真接頭辞で同じ終点なら非空ループとなり、減少量で排除できる。それ以外は分岐した仕事を丸ごと読み、共通の尾部以降だけを帰納する。この段階で両方とも開き記号と葉を含むので、一文字の冪の条件も同時に処理できる。
2. **可逆性を外部の一般補題として使う（不採用）**。反例として状態 \(0,1,2,3,4\) と、定義される遷移が (0\xrightarrow{b}1\xrightarrow{b}3)、(0\xrightarrow{c}2\xrightarrow{c}3)、(4\xrightarrow{b}0) のみのオートマトンを取る。各文字は部分単射で、グラフには閉路もない。だが (bb,cc) が (0) から (3) を結んでも、\(bb\) は \(4\) を始域に持ち \(cc\) は持たない。従って、構文上の完全仕事の始域を確かめる必要がある。
3. **逆向きにも同じパーサで読む（保留）**。各 (W_i) の反転閉性は簡単だが、前向きの終点に対応する逆向きのスタックの同定が新たに必要で、直接の逆遷移の説明より短くならない。

#### (d) 推奨案（LaTeX）

遷移表と \(\mathsf{run}_w\) の定義、補題の主張は保持し、証明環境のみ以下に置換する。

```latex
\begin{proof}
Assign weight \(4^i\) to \(X_i\) and weight \(1\) to each closing
marker. Each transition strictly decreases total stack weight, since
even a binary opening replaces \(4^i\) by \(2\cdot4^{i-1}+1\).
For a stack \(X_i Z\), the first passages to \(Z\) are exactly the
words in \(W_i\): at level zero the task is popped by \(\llf\),
and an opening at level \(i>0\) is followed by one or two first
passages for \(X_{i-1}\) and then the matching closing letter.
This follows by induction on \(i\), since each pushed task must be
removed before touching the stack below it. In particular the
language from \(X_n\) to the empty stack is \(W_n\).

Call \(X_{i-1}\bar\lb_i\), \(\bar\lb_i\), and \(\bar\lc_i\) the
frames at level \(i\). A reachable nonempty stack has a top of
level \(j\), followed by a frame at each level \(j+1,\ldots,n\)
in that order. Initially the frame list is empty. An opening at
level \(j\) installs a frame at level \(j\) below the new top
\(X_{j-1}\). A pop exposes the first symbol of the next frame,
if present; in a two-symbol frame the remaining marker is then
the frame at its original level. This proves the invariant.
The rule for \(\llf\) is injective by restoring \(X_0\).
For each of \(\lb,\lc\), an opening can be inverted using the
level of the new task. A closing pop can be inverted by taking
the marker of that letter one level below the lowest remaining
marker subscript, or at level \(n\) if empty. These two kinds of image
are disjoint: a nonempty frame list begins with a marker or
with a task followed by a binary marker, whereas the opening
images begin with two tasks for \(\lb\) and a task followed by a
unary marker for \(\lc\). Thus every \(\mathsf{run}_w\) is injective
on its reachable domain.

We next show that each word in \(W_i\) acts on reachable stacks
exactly by popping top \(X_i\). The positive assertion is the
first-passage property. For the domain restriction, proceed by
induction on \(i\); the base is the \(\llf\) rule. At level \(i>0\),
after its first letter the word must read a whole \(W_{i-1}\)-word,
which requires top \(X_{i-1}\) by induction. If its first letter
opens \(X_j\), this forces \(j=i\). If its first letter is instead a
closing pop, the exposed frame must be \(X_{i-1}\bar\lb_i\).
The first child pops \(X_{i-1}\); now the binary marker cannot
read the closing unary letter of the unary word or the second
\(W_{i-1}\)-word of the binary word. This excludes the pop case.

For two paths with common reachable endpoints, factor off the
longest common prefix of their input words. If one suffix is
empty, the other is empty by strict decrease of weight. Otherwise
their first letters differ, hence they open \(X_i\) in different
ways on a common stack \(X_i Z\). If both stay strictly above \(Z\),
their opposite closing markers immediately above \(Z\) prevent
a common endpoint; if only one reaches \(Z\), its endpoint has
weight at most that of \(Z\) and the other's has greater weight.
Thus both have prefixes in \(W_i\) reaching \(Z\), and these
prefixes have the same partial action by the domain assertion.
Induction on the sum of the input lengths gives the same partial
action for the remaining suffixes from \(Z\). Composing the three
pieces proves equality of the original partial actions, including
their domains. This differing-letter case requires \(i>0\), so both
input words contain an opening letter and the leaf letter from their
complete \(W_i\)-segments. It is impossible if either word is a power
of a single letter.

Finally, if \(uxv,uyv\in W_n\), \(u\) gives a common reachable start
for \(x,y\), and injectivity of \(\mathsf{run}_v\) gives a common
endpoint. Equality of the partial actions then gives
\(\Dist_{W_n}(x)=\Dist_{W_n}(y)\).
\end{proof}
```

#### (e) 検証

- (4^i>2\cdot4^{i-1}+1) は (i\ge1) で成立。閉じ記号の pop と葉の pop は重みを一つ減らす。尾部を一度読んだ経路は、重みが減るため、尾部をまだ保持する経路の終点と一致できない。
- 一番下ではなく**最初（最低レベル）の枠**が、pop した閉じ記号の添字を復元する。空リストのときは (n)。開きの二種類は同じ入力では比較しない。同じ入力の開きと閉じは先頭二記号で区別できるので、接尾辞 (v) の単射性が従う。
- 完全タスクを別のレベルから読み始める可能性は、最初の子の始域を帰納的に使って除外する。最初の入力が閉じのケースでは、残った最初のフレームがバイナリ用であるため、次が単項の閉じ記号でも、二番目のタスクでも失敗する。空スタックには最初から遷移がない。
- 最長共通接頭辞を取り除いた後の異なる最初の入力は、同じ reachable stack から可能なので (X_i) での二択に限られる。両者が初めて同じ尾部に到達した時点から残りを取ると長さ和が厳密に減る。接頭辞・仕事・残りの三つの部分作用を、到達可能スタックの上で合成して結論を得る。比較語が一文字の冪なら、分岐した仕事を丸ごと含むケースに入れない。
- 任意の外側 ((u',v')) で一方を受理する実行は、もう一方を同じスタックから実行可能で、同じスタックで終える。従って最後の分布等号は、単なる初期の共有外側での等号ではない。

#### (f) 長さ

空白を除く証明環境：3,755 → 3,136 文字。基準 TeX 総量 106,210 文字に対する29頁比例換算では、約 1.03 → 0.86 頁（差 0.17 頁）。共通の遷移表・補題文は差に含めない。No. 3 と合わせて作業コピーに挿入したときは英語版全体が29→28頁、最終ログに警告・未定義参照・ボックス警告なし。原稿ファイルは変更していない。

#### (g) 波及

No. 3 の二トークン同期を使う条件と、投影された文脈への作用の移送に必要な主張は不変。日本語版は同じ最長共通接頭辞の議論へ変更可能。新版で追加した記号はない。付録 C・記号検査に変更不要。

#### (h) 価値

解析器が逆向きにも決定的であることと、「異なる分岐を完了すれば同じ仕事を消費したことになる」性質を区別した。共通接頭辞と完成した仕事をまとめて剥がすので、一文字の冪の処理を一文字ずつの帰納から独立させられる。

#### (i) 計算による確認

`python3 p11_pe_lower_check.py 4`。(n=0,1,2,3) の到達スタックから全ての定義済み経路を列挙。受理集合、単文字作用の部分単射性、(W_i) の正確な始域、同端点経路の全作用の一致を照合し、一文字の冪が二つ以上の語を含む同端点の経路クラスに入らないことを確認する。計算は有限の回帰検査に留まる。 走査数（深さ 0, 1, 2, 3）は、スタック 2 / 7 / 22 / 67、ラベル付き経路 3 / 23 / 185 / 2474、端点ペア 3 / 22 / 144 / 1005。すべて通過。

### No. 5 Proposition 6.2: 遷移表による判定

#### (a) 現状の構造

命題 6.2（`prop:fibre-automaton`）：遷移表で与えた型付けについて、(F) の失敗を「合流可能な対を固定する相異なる等長語」に帰着し、ラベル付き対グラフの SCC で線形時間（対グラフの大きさに対して）判定する。現行証明は、悪い冪等元→対、帰還作用から最小階数冪等元→悪いファイバー、SCC 検査、DAG 到達可能性からの帰着の四段階。

#### (b) 本質

対を固定する作用の冪を取っても対は固定される。したがって、その対が合流可能なら、そのような冪等作用の像で非単射な局所作用が存在する。課題は同じ作用を持つ相異なる二語を同時に作ることで、局所群を選ぶ必要はない。SCC の分岐も、始点までの共通接頭辞を付けなくても、分岐頂点自身を証人対にできる。

#### (c) 模索した候補（不採用を含む）

1. **採用：等長ブロックで衝突を強制。** 二種類の同じ長さの帰還語は、固定長に切れば元のブロック列が一意に復元できる。ブロック列の個数が有限半群の大きさを越えれば、同じ作用への衝突が生じ、その共通作用を冪等化する。最小階数選択・サンドイッチを群の中に入れる段取り・群指数をまとめて消せる。
2. **不採用：一方の帰還語を単独で冪等化し、他方を挿入。** 二つ目の作用は対を固定しても冪等元の像のその他の点を潰せるので、その局所作用が可逆とは限らない。例：4 点で $x$ の作用が恒等、$y$ は $0,1,2$ を固定して $3$ を $2$ に送る。$x$ を何乗しても恒等であり、$y$ の挿入は階数を下げる。現行の最小階数の工夫を残すなら正しいが、候補1はこの障害そのものを回避する。
3. **追加の強化（主稿には推奨しない）：3 文字固定でも困難。** 出次数 2 以下の DAG を使う（頂点ごとに出辺を列挙し、各選択点で「その辺を取る」か「次の選択点へ」を選ぶ有向鎖に展開すれば、一般の DAG から対数領域で帰着できる）。既存頂点と別に入口 $o$、トラップ、完了を置く。二文字 $a,b$ で第1、第2の出辺を選択し、欠けた出辺はトラップへ、目標は両文字で完了へ。入口では $a$ が自己ループ、$b$ が元の始点へ送る。両文字はトラップと完了を固定し、第3の文字は完了以外を入口へ戻す。到達時は入口と完了の対が $a$ およびリセットで固定され、かつ合流可能。非到達時、完了を含まない対の帰還語にはリセットがなく（対が一旦合流し、あるいは片方が完了に留まるため）、DAG の頂点も帰還できない。残る入口とトラップの対の帰還語は $a^+$ のみ。完了を含む合流可能な対のもう一方は目標に到達できる DAG 頂点で、その頂点にはリセット後の入口から到達できず、リセットなしでは帰還できない。よって同じ判定で NL 困難。新しい主張と符号化の検証を本文に増やすより、長さ優先なら元の入力条件を維持する。

#### (d) 推奨案（LaTeX）

```latex
\begin{proof}
For an idempotent transformation \(e\), restriction to
\(\operatorname{im}(e)\) faithfully represents \(e\mathsf Se\):
each \(ete\) first applies \(e\). Since a finite monoid of
permutations is a group, \(e\) is bad exactly when its image
contains a mergeable pair. Indeed, any word merging two points
of the image can be sandwiched by \(e\) to give a nonpermutation
of the image. If \(x_1,x_2\) are noncommuting names of a bad
\(e\), then \(x_1x_2\) and \(x_2x_1\) are distinct equal-length
words fixing such a pair.

Conversely, suppose \(x_1,x_2\) are distinct equal-length return
words at a mergeable pair. Concatenating \(d\) blocks chosen from
\(\{x_1,x_2\}\) gives \(2^d\) distinct equal-length return words.
For \(2^d>|\mathsf S|\), two have the same action. Raising both
words to the same idempotent power of that action gives distinct
equal-length names of one idempotent. It is bad because its
image contains the pair, and its two names cannot commute:
commuting words of equal length are equal.

Form the graph on ordered state pairs, with edges labelled by
the letters acting on both components; different labels count
separately even for parallel edges. Reverse reachability from
the diagonal finds the mergeable pairs. Two distinct equal-length
return words give a vertex in their strongly connected component
with two differently labelled internal edges, by their first
differing letter. Conversely, from such a vertex, take each of
the two edges and a return path. The resulting two words begin
with different letters, so their concatenations in opposite
orders give distinct equal-length returns. Mergeability is
constant on each strongly connected component. Thus checking
for internal branching in mergeable off-diagonal components
takes \(O(|\mathcal Q|^2|\Sigma|)\) time. Failure is in
\(\mathsf{NL}\): guess the branching vertex, its two internal
edges, paths back to that vertex, and a path to the diagonal.
The paths need not be longer than the number of vertices.

For hardness, reduce reachability from \(i_0\) to \(i_*\) in a
directed acyclic graph. Add a trap and a done state. Each edge
letter sends its source along that edge and all other graph
vertices to the trap. A finish letter sends \(i_*\) to done
and every other graph vertex to the trap. These letters fix
trap and done. Two differently named resets send all states
except done to \(i_0\) and fix done. If the target is reachable,
the pair consisting of \(i_0\) and done is mergeable and both
resets fix it. Otherwise no word from \(i_0\) reaches done:
the part after the last reset, if any, would have to follow a
graph path to \(i_*\). No pair avoiding done can return by a
nonempty word: it cannot visit the absorbing done state, a
reset would merge it, and without a reset a graph vertex
cannot return by acyclicity. A mergeable pair involving done
has its other state at a graph vertex that reaches \(i_*\)
without a reset. Returning to that vertex would require a
reset and then a path from \(i_0\) to it, contradicting
nonreachability of \(i_*\). The construction takes logspace.
The Immerman--Szelepcs\'enyi theorem transfers both membership
and hardness for failure to the positive test.
\end{proof}
```

#### (e) 検証

- 局所作用を像に制限すると、任意の入力点での出力はその $e$ による像で決まる。従って忠実。有限個の全単射は積閉包と有限位数により逆元も含む。像上で対を合流させる語 $y$ は $e\,s(y)\,e$ でも合流させる。逆に非全単射な局所作用は有限像の二点を合流させる。
- $x_1x_2,x_2x_1$ は $e^2=e$ により同じ冪等作用、非可換性により相異なる。逆向きでは $d$ 個の等長ブロックの境界が共通なので $2^d$ は語の個数。$s$ の値が一致する二つの語を $w,w'$ とし、その作用の冪等指数を $m>0$ とすると、$w^m,(w')^m$ の最初の長さ $|w|=|w'|$ のブロックが異なるため、冪等化後も相異なる。二語はどちらも同じ対を固定するため、その対は冪等元の像にある。等長かつ可換なら連結積の先頭 $|w|$ 文字の比較だけで同じ語になる。
- 帰還語の途中に出る頂点は出発点と相互到達可能。分岐の逆向きでは同じ SCC の各出辺の終点から始点へ帰還できる。合流可能性は対グラフで対角への到達可能性であり SCC 全体で一定。対角は前方不変なので、選ぶ分岐頂点を非対角とする。
- DAG 帰着でリセットなしの帰還を排除する際、完了を避けた相異なる二状態のうち少なくとも一方はグラフ頂点（残る補助点は一つのトラップのみ）。完了に合流するには、リセット後からの経路は不可という前段が必要。対角への単純経路および各帰還単純経路の長さは対グラフ頂点数で有界。したがって対・ラベル・カウンタを保持するだけで失敗を NL で検証できる。

#### (f) 長さ

証明環境のみ：空白を除く 3,494 → 2,707 文字。英文 TeX 総計 106,210 文字に対する 29 頁比例で 0.954 → 0.739 頁（約 0.214 頁減）。命題・直後の LG 比較は変更しない。一時コピー上の実ビルドは、基準・No. 5 単独・No. 10 単独・両方採用がいずれも英文29頁。いずれも最終ログに警告・未定義参照・はみ出しなし。原稿への変更は未保存。

#### (g) 波及

LG との対比を述べる直後の段落はそのまま成立。付録 C の次数や学習定理への影響なし。日本語版は「最小階数」の段落を固定長ブロック・鳩の巣原理による説明に置換する。$d$ と $m$ は局所変数で、$m$ は現行の同じ箇所の指数を継承する。チェック対象の $\mathcal Q,x_1,x_2$ を維持する。$\mathsf S_0$ が不要になる。採用時は日英両版更新後に、`check_notation.py` の diagnostics の必須タプルからこの記号だけを外す。

#### (h) 価値

局所群を探さず、有限作用に対して異なる語が衝突することだけで逆向きが通る。SCC 分岐とラベルの違いの関係も、関係する対を分岐頂点に取り直すことで直接説明できる。

#### (i) 計算による確認

`p11-pe-diagnostics.py` は、1–3 状態の 1–3 文字の全遷移表と 4 状態の固定乱数標本を、生成半群の明示列挙と積オートマトンで照合する。また、5 頂点以下の上三角型・出次数 2 以下の DAG の全始点終点で候補3の帰着を検査する。20,926 表（失敗 15,380 表）、悪い冪等元のファイバー 72,728 件、DAG 16,377 組（到達 6,941 組）がすべて一致した。正しさの根拠は上の証明であり、有限検査は対角・平行辺・リセット等の数え落としに対する回帰検査。

### No. 6 §5.3: ブロックから語へ

#### (a) 現状の構造

§5.3 は純粋な短い代表元を文法に追加し、最短の外側型の語を考える。Simon の因子化木で定数個の純粋片と単一ブロックに切り、文法の導出木で境界に通じる道を数える。最後に元の字母へ復帰する（復帰段落は No. 2 に計上）。

#### (b) 本質

外側型の語を切る箇所の数が、元の文法や語長ではなく型付けだけに依存すること。因子化木の高さや、多分岐節の全体構造は必要ない。

#### (c) 模索した候補（不採用を含む）

1. **採用:** 区間自身の型でなく、その左の接頭型を保存する。接頭型 \(p\) が区間 \(x\) の前後に現れれば \(p\,s(x)=p\) であり、\(s(x)\) を冪等冪にしても \(p\) が変わらない。したがってその冪は外側で、(F) を \(x\) の冪に適用できる。この観察を「同型の最後の境界に飛ぶ」という貪欲法と合わせる。
2. **成立するが不採用:** \(B_e\) の極大ラン \(2q_{\mathsf S}\) 個から \(q_{\mathsf S}\) 個の非純粋区間を切り出し、§5.2 の型条件で外側性と矛盾させる。残りのギャップは端点対を区間型で彩色する三角形論法で定数長。これは自足的だが、二段階でしかも型付け依存の定数が大きい。
3. **注意:** \(p\,s(x)=p\) から直接 \(s(x)\) が冪等とは言えない。零元と位数 2 の群を合併した半群なら、\(p=0\), \(s(x)\) を群の非単位元に取れる。上の証明は冪等冪を取った後も \(p\) が変わらないことを使い、元の語に冪が出現するとは仮定していない。

#### (d) 推奨案（LaTeX）

§5.3 の冒頭（リテラル追加と復元）を残し、因子化森林と導出の長さの段落を次に置換する。最後の復帰段落は独立に No. 2 の案へ置換できる。

~~~latex
\paragraph{A bounded number of pieces.}
Write \(p_i\) for the type of the prefix ending at block boundary
\(i\), with the fresh identity at boundary zero. If \(p_i=p_j\)
for \(i<j\), the intervening block word \(x\) satisfies
\(p_i\widehat s(x)=p_i\), where the type is applied to its spelling.
Hence \(p_i\widehat s(x)^m=p_i\) for every positive \(m\).
Take \(m\) so that \(e=\widehat s(x)^m\) is idempotent.
As \(p_i\) is outside and \(K\) is an ideal, \(e\) is outside.
Then \(x^m\) is an aligned name of \(e\), so it is a power of
\(B_e\). Therefore \(x\) is itself a power of \(B_e\).

From the current boundary \(i\), jump to the last boundary \(j\)
of type \(p_i\), taking the intervening pure piece if \(i<j\).
If \(j\) is not the end, take the next block as a singleton and
iterate from \(j+1\). Every chosen prefix type is thereby used
at most once. The fresh identity contributes at most one
singleton and each of the other at most \(|\mathsf S|\) choices
contributes at most two pieces. Thus there are at most
\(2|\mathsf S|+1\) pieces.

\paragraph{Length in a shortest derivation.}
At the specified label choose a shortest yield of the given outside
type, with node count as the tie-breaker. By
Lemma~\ref{lem:contract}, a path in its parse has \(O(N)\) nodes
for the given typing, where \(N\) is the slice label count.
Write \(\tau_{\rm pure}\ge1\) for the maximum length of an added
literal (or one if none was added). A subtree yielding a power of
\(B_e\) has length at most \(\tau_{\rm pure}\): it has type \(e\)
and its label has a pure literal alternative. Indeed restoring
any new leaves in a pure yield to old pure words preserves
purity. Thus a longer pure subtree could be shortened at that
label, preserving the root type.

Mark the first position of each piece and keep the paths to
their literal leaves. A subtree off these paths lies entirely in
one piece, since crossing a boundary would include a mark. Its
yield thus has length at most \(\tau_{\rm pure}\). There is at
most one off-path child per internal node of the retained union,
and each retained literal leaf has length at most \(\tau_{\rm pure}\).
The bounded number of paths therefore gives the length bound
\(O(N\tau_{\rm pure})\).
~~~

#### (e) 検証

1. 非空接頭語の型は全て外側。もし接頭語の型が \(K\) なら、後続の型を掛けても \(K\) から出ない。空接頭語に割り当てる新単位元だけは元の半群の外で、非空接頭語と衝突しない。
2. 接頭型が一致した場合、帰納法で \(p_i\widehat s(x)^m=p_i\) が全ての \(m\) について成立。冪等冪 \(e\) は \(K\) に入らず、\(x^m\) のブロックはすべて \(B_e\)。したがって最初の \(x\) も純粋である。
3. 最後の同型位置まで跳び、直後の単一ブロックまで取るので、次の開始位置ではその型は二度と使われない。開始位置は毎回進み、取り出した片の連結が全語となる。従って \(2|\mathsf S|+1\) 片以下。
4. 純粋になった新しい導出の各リテラルは純粋な代替としてのみ追加されている。もし \(B_e\) だけからなる語の葉なら、そのリテラルは \(B_e\) のべきであり、追加以前の同じ文字のべきへ復元できる。古い純粋証人が存在するので該当ラベルに代替がある。
5. 境界をまたぐ部分木は次の片の最初の位置を含む。葉が複数ブロックを出す場合でも、印を含む葉を保持し、その全出力は長い新規リテラルで最大 \(\tau_{\rm pure}\) または旧一文字。覆う部分木の数を多項式に保ち、型の縮約とは別に幅を制御する。

#### (f) 長さ

§5.3 中央のみで 2,031 → 1,848 非空白文字、同じ分母で約 0.05 頁減。No. 2 と重複なし。推奨理由は主として自足性、片数定数の改善、短い直接証明。コンパイル未実施。

#### (g) 波及

次数は不変。付録 C の「forest cut count」は「bounded piece count」に変更。序論・証明概観・日本語版も「同型接頭辞による区間」に同期。Simon/Kufleitner の引用が本文中の他所にない場合に限り参考文献から削除可能（変更前の引用判断とは異なる証明案）。\(p_i\) は型の添字付き表記で、この段落内に限定する。

#### (h) 価値

外側の接頭型が同じ、という直接検証できる不変量で分割が決まり、境界を求めるには接頭型の列と最終出現位置だけでよい。元の指数的な片数定数も線形 \(2|\mathsf S|+1\) に改善し、文法サイズの次数は維持する。Proof exploration の No. 7 担当の提案を採用した。

#### (i) 計算による確認

`check_outside_cover.py`: 3 元までのすべての結合的乗積表を列挙し、端点の貪欲法を 366 例で確認。二文字字母で全射かつ (F) を満たす 261 個の型付けについて、固定シードで得た外側語 2,353 本で、最終出現を用いた貪欲分割が元の語を復元し、片数上界を満たし、跳躍区間が全て適格な純粋語であることを確認した。ラン＋ギャップの別案の条件も確認した。二つの無印文字をもつ U_1 は負の対照で、(F) 違反とラン数超過を検出した。有限検査は任意長の証明の代わりではない。

### No. 7 Proposition 5.4: 最小イデアルへの帰着

#### (a) 現状の構造

補題 `lem:augment` で外側の代表元を長さ `τ₀` 以下のリテラルとして追加し、補題 `lem:contract` で最短の同型導出の高さを制御する。長い部分木はすべて型が最小イデアル `K` 内にある。元の証明は横に並ぶ長い部分木を交互に固定し、各隙間の Rees 群座標への寄与を定義し、旧・新の接頭積の比で連続する短縮箇所を選ぶ。

#### (b) 本質

必要なのは「各隙間の寄与の独立性」を逐一区立てすることではなく、旧・新の二つの接頭積が同じ行と列にあるとき、その差を表す**一つの左作用**が、どんな右側の語を付けても可換すること。最初の固定部分木が共通の行を与え、各切断点直前の固定部分木が旧・新に共通の列を与える。置換それ自体が型を保存する必要はない。

#### (c) 模索した候補（不採用を含む）

1. **Rees 行上の左群作用を使い、接頭積そのものを比較する（採用）**。座標差をある元による左乗法として実現すれば、結合律で任意の右側の語との可換性が一度で出る。各隙間に右単位元を入れて座標を計算する必要はない。
2. **Rees 座標を一切使わず、Green の左右イデアルで書く**。有限最小イデアルの各元が極小右イデアルに属することは、極小右イデアルの任意の左移動が極小であり、それらの和集合が両側イデアルであることから従う。左も対称。共通の右イデアルと一つの極小左イデアルの交叉内の冪等元を \(k\) とすると、交叉は群 \(k\mathsf Sk\) である。同行同列の \(x,y\) に \(xp=k,y=qx\) を取れば、\(\upsilon=yp=qk\) がその群に属し \(\upsilon x=y\)。一意性は右から \(p\) を掛ければ従う。この案も成立するが、現稿が既に Rees 表現を使うため、独立した一般化が必要にならない限り記法を追加するコストが勝る。
3. **固定部分木を挟まず、任意の隣接する箇所を同じ接頭積比較で扱う**。この推論は不可。たとえば自明群の \(2\times2\) 矩形帯では群座標差は常に自明だが、最後の変更が列を変えれば積全体が変わる。これはアンカーなしの座標比較への反例で、別手法による幅の改善を否定しない。

#### (d) 推奨案（LaTeX）

命題・ラベルはそのまま。直前の導入段落を含めた差し替え案：

```latex
We now shorten yields whose types lie in the minimal ideal, using
short representatives for the outside types. The key is that left
translation of a group coordinate commutes with every right extension.

\begin{proposition}[Reduction to the outside types]\label{prop:minimum-reduction}
Fix an onto finite typing and a reduced binary positive word grammar
for a substitutable language. Suppose every realized type outside
the minimal ideal has a distribution representative of polynomial
length at the corresponding label. Then all realized types have
polynomial-length representatives. No rectangularity hypothesis is
required.
\end{proposition}
\begin{proof}
Write \(K=I\times H\times J\) in completely simple Rees form
\cite{Rees1940}. Let \(\upsilon\cdot(i,h,\xi)=(i,\upsilon h,\xi)\) for \(\upsilon\in H\).
On row \(i\) this action is left multiplication by
\((i,\upsilon P_{\xi_0 i}^{-1},\xi_0)\) for any \(\xi_0\in J\).
In particular, for \(x\in K\) and \(p\in\mathsf S^\sharp\),
\[
 (\upsilon\cdot x)p=\upsilon\cdot(xp).
\]
Indeed, right multiplication preserves the row: an idempotent in
that row is a left identity for \(x\), hence also for \(xp\),
and the Rees product shows that it can fix only its own row.
Dually, left multiplication preserves the column.
Two elements of the same row and column differ by a unique such
translation, since their group coordinates determine \(\upsilon\).

Insert the outside representatives as literal alternatives, and
let \(\tau_0\) bound their lengths and the ordinary shortest yields.
Fix a shortest yield of a prescribed type in \(K\) at a label in
the augmented grammar, minimizing nodes among ties. By
Lemma~\ref{lem:contract}, its height in label nodes is at most
\(N|\mathsf S|\) for \(N\) labels. Subtrees with yields longer than
\(\tau_0\) have types in \(K\), since otherwise a literal alternative
would shorten the yield without changing its type.

Suppose \(2|H|+1\) such subtrees are pairwise incomparable.
Keep the odd-positioned ones in left-to-right order unchanged.
In each gap between successive kept subtrees, replace the one
even-positioned subtree by an ordinary shortest yield. Number the
kept subtrees from \(0\) to \(|H|\). From the start of the first kept
yield to the end of kept yield \(m\), denote the old and new product
by \(k_m\) and \(k'_m\). Both have the row of the first kept
subtree and the column of kept subtree \(m\). Write
\(k'_m=\upsilon_m\cdot k_m\).
There are indices \(i<j\) with \(\upsilon_i=\upsilon_j\). If \(q\) is the type
of the new intervening segment, then
\[
 \upsilon_i\cdot(k_iq)=(\upsilon_i\cdot k_i)q=k'_j=\upsilon_i\cdot k_j.
\]
Thus \(k_iq=k_j\). Shortening just the subtrees between these
two cuts therefore preserves the type of the full yield and
strictly decreases its length, a contradiction.

There are at most \(2|H|\) long subtrees at each depth. If the root
is long, the long nodes form a rooted subtree with at most
\(2|H|N|\mathsf S|\) nodes. A long node is not a literal leaf and
has at most two short children. These children account for the
entire yield, so its length is at most
\(4|H|N|\mathsf S|\tau_0\); a short root already has length at most
\(\tau_0\). Lemma~\ref{lem:augment} identifies this yield with a
distribution representative at the original label.
\end{proof}
```

#### (e) 検証

- 左作用の式は、Rees 積の先頭の群座標が \(\upsilon P_{\xi_0 i}^{-1}P_{\xi_0 i}h=\upsilon h\) になることから得られる。添字 \(\xi_0\) は共通行のどの列でもよい。\(p=\mathbf 1_\sharp\) の場合も作用式は成り立つ。
- 行を保存するので、右延長前後で**同じ左乗法元**が同じ左作用を実現し、作用式は結合律そのもの。非可換群を仮定してよく、因子の順序を交換していない。
- 旧・新の接頭積は、同じ \(K\) 型の先頭・末尾アンカーを含む。列の一致は両者の各切断点での一致であり、異なる切断点で列が同じである必要はない。行・列が一致すると群座標から \(\upsilon_m\) が一意に取れる。
- \(|H|+1\) 比較に鳩の巣を使う。新旧切断点の間の \(q\) は新語を順に積んだもの。表示式の左作用は逆作用 \(\upsilon_i^{-1}\) を持つので消せる。上の等式に旧接尾部と旧外部を掛ければ完全な型が保存される。
- 最短導出で選んだ部分木は互いに素で、各短縮が厳密。長い子の親も長いため、短い境界子で語全体を重複なく覆える。リテラルの長さは \(\tau_0\) 以下、分岐数は高々二。空規則のない陽性文法なのでノード型に新しい単位元を数えない。
- 追加リテラルを元の同型・同分布の語に戻す補題により、結論は元の文法での「同型・同分布」であって単なる短い型の証人ではない。

#### (f) 長さ

共通の小節見出しを除く導入・命題・証明で、空白を除く TeX 文字数 3,444 → 2,811（18.4% 短縮）。入力展開後の英文全体 106,210 字を29頁として 0.94 → 0.77 頁の換算。実コンパイルなし。

#### (g) 波及

付録 C の寄与は従来どおり解析木の高さ由来の \(O(N)\) 一因子だけ。最終次数は変わらない。採用時には日本語版の Rees 計算を左作用に置き換え、節ごとの記号監査で 列添字などを使う箇所は新式を確認する。元のラベルは維持。

#### (h) 価値

最小イデアルでの短縮の理由を、サンドイッチ行列の逐次計算でなく、変更に対する二つの接頭積の差が右延長と可換することとして示せる。有限群上の「安全に区間を交換する」原理が独立して見える。No. 1 の Claim 3 は、両側の固定アンカーがすべて同じ冪等型で、旧寄与がすべて群の単位元の場合に対応する。

#### (i) 計算による確認

`p11-pe-7-check.py`。非自明なサンドイッチ行列 \(P=\left(\begin{smallmatrix}1&1\\1&(012)\end{smallmatrix}\right)\) を持つ \(2\times2\) の \(S_3\)-Rees 半群に単位元を付加。結合律15,625件・左作用式3,600件を全数検査し、各6箇所の短縮を含む5,000件の固定種の例で置換後も積が保存されることを確認した。共通の最終アンカーなしで列が変わる反例も検査した。いずれも有限検査であり、文法定理の証明は(d)による。

### No. 8 Proposition 3.4: テキスト学習者

#### (a) 現状の構造

Proposition 3.4 は、健全・被覆のある再構成作用素から、非空の目標を同定するテキスト学習者を作る。保存された文法が新しい観測を拒絶した時、またはテキストで最初の重複を見た時に観測集合全体から文法を再構成する。依存は Proposition 3.2 と Theorem 3.3。後半で、特性標本を一度ずつ読み、最も安い要素を再提示して短いロックを得る。

#### (b) 本質

学習極限で安定すべきなのは言語だけでなく**文法そのもの**。ここで最初の重複は正しさの検査ではなく、拒絶がないときにも再構成を一回だけ強制する合図である。収束には、特性標本の到着後に再構成が起こらない場合と、起こる場合の二分で十分。重複の有無でテキストを分ける必要がない。

#### (c) 模索した候補（不採用を含む）

1. **標本到着後の再構成回数を直接数える（採用）。** 以後の最初の再構成で正しい文法になり、残り得る合図はまだ消費していない最初の重複だけ。以後の再構成が一度もなければ、保存文法がすべての後続語を受理するので同じ結論。この議論は \(\Wrec\) の細部や集合単調性ではなく、健全性、被覆、特性標本、空集合からの空言語だけに依存する。
2. **新しい観測のたびに再構成する（不採用）。** 特性標本後に言語が等しくても文法の符号は変わり得る。たとえば \(L=a^+\)、\(a\) を含む集合には常に \(a^+\) の文法を返すが、観測集合に応じて到達不能な付加規則の数を変える作用素を考える。\(a,a^2,\ldots\) のテキストで常に再構成すれば、正しい言語を出し続けても TxtEx の構文的収束はしない。これを避けるための CFG 等価性判定は導入しない。
3. **拒絶時だけ再構成する（ロックの証明には不採用）。** 抽象的な単調再構成でも、例えば \(L=\{a,b,c\}\) で \(a\) を見た時に \(\{a,b\}\)、集合 \(\{a,b\}\) からは \(L\) を返し、それ以外では観測集合を返す作用素（ただし \(a\) を含む上位集合では \(\{a,b\}\) を含める）なら、標本 \(a,b\) だけでは再構成が起きない。従って健全性などの抽象的仮定だけからは同じ短いロックは保証できない。これは \(\Wrec\) 自体に対する不可能性の主張ではない。

#### (d) 推奨案（LaTeX）

定理文は現状のまま。以下で証明全体を置換する。

~~~latex
\begin{proof}
Store the distinct observations, the current grammar (initially
\(\Wrec(\emptyset)\)), and a bit recording whether a datum has
repeated. On each observation rebuild from all observations seen
so far if the stored grammar rejects it or if it is the first
repeat; otherwise retain the grammar. After every step the stored
language lies between the observed set and the target \(L\).
At a rebuild this follows from soundness and coverage; otherwise
the new observation was already accepted.

On any text for \(L\), a characteristic sample \(\mathcal F\) has
appeared by a finite stage. If there is no subsequent rebuild, the
single grammar retained from that stage accepts the entire text
by the invariant, and hence generates \(L\). Otherwise the first
subsequent rebuild is exact, since its data contain \(\mathcal F\).
No further observation can then trigger rejection; only the first
repeat, if still pending, can cause one more exact rebuild. Thus
the grammar itself eventually stops changing.

The sample \(\mathcal F\) is nonempty, since \(\Wrec(\emptyset)\)
generates the empty language. List its elements once and repeat
one of minimum cost. This is the first repeat and forces an exact
rebuild. On every continuation in \(L\) neither test can trigger,
so this prefix locks even the grammar code at the stated cost.

A prefix \(\sigma\) has at most \(\mathrm{cost}(\sigma)\) observations and
\(O(\mathrm{cost}(\sigma)^2)\) factor occurrences described by their two cut positions.
Grouping them by exterior context and type, computing classes and
enumerating literal and binary rules are polynomial in \(\mathrm{cost}(\sigma)\).
Context-free membership is polynomial, and each step makes at most
one reconstruction.
\end{proof}
~~~

#### (e) 検証

- 観測前の集合で重複を判定し、更新に使う集合は観測後の集合。両条件が成立しても再構成は一回だけ。初期文法は空言語なので不変量の基底を満たす。
- 標本を含んだ最初の時刻から再構成がない場合、それ以前の観測はその時点の不変量、以後の観測は各時点の不変量で同じ文法に含まれる。テキストの値域が \(L\) なので完全性が出る。再構成がある場合は、最初の再構成が特性標本の定義から正確で、その後の再構成は最大一回。重複がないテキストも両分岐に含まれる。
- 最安要素は空語でもコスト1。標本が非空で、重複まで余分な語を加えないのでコストは指定どおり。合図は使い切っており、任意の \(L\) 内延長で、文法の言語だけでなく文法コードも同じものを保持する。
- 各長さ \(\ell\) の観測語に \((\ell+1)(\ell+2)/2\) 個の切断がある。空語のコスト1を含むため、合計 \(O(\mathrm{cost}(\sigma)^2)\)。外側の文字列と有限の型は文字列として比較・計算でき、各再構成規則は因子の一切断に、各マージ辺は因子出現の対により列挙可能。保存文法のサイズも以前の接頭辞コスト の多項式以下。単項や空規則があっても区間表の有限飽和で文脈自由メンバーシップは多項式。

#### (f) 長さ

証明のみ、旧 1,669 字（0.46頁換算）→新 1,484 字（0.41頁換算）。基準版・No. 8 のみ差替えた版とも別ディレクトリで `latexmk -pdf` により全29頁、未定義参照・警告・ボックス診断なし。

#### (g) 波及

No. 9 の標本構成と独立に適用でき、その強化を採用しても主定理の次数は変わらない。必要なら No. 11 で「標本から最安の一例の追加で構文的ロック」の一文で参照する。\(\mathrm{cost}(\sigma)\) は既出の証拠コストの局所表記であって、新たな尺度ではない。対訳および alignment の英語ソースピンを同期し、表で新しい尺度を導入しない。

#### (h) 価値

最初の重複の役割と収束の本質が分離する。証拠到着後の全再構成回数が高々二回と読み取れ、言語同一性の判定を隠していないことが見える。有限標本の仕組みを持つ他の正データ学習者にも移植できる。

#### (i) 計算による確認

`p11-pe-learning-check.py` は、3語の目標を含む健全・被覆・単調な作用素を全列挙し、同じ言語でもデータ集合ごとに異なる文法コードとして扱った。先頭4項の全順序と巡回する完全接尾辞で 10,125 通り、全特性標本のロックと長さ3の全延長で 13,095 通りを検査。各重複で再構成するように意図的に壊した版では、後者のうち 5,820 通りで文法コード不変性が破れ、検査が言語一致だけでなくコード不変性を見ていることを確認した。無重複の無限テキストは有限実験の範囲外であり、(e) の場合分けで扱う。

### No. 9 Theorem 3.3: 特性標本

#### (a) 現状の構造

Theorem 3.3 は、保持された型付きラベルごとの分布代表元から、\(\Wrec\) の特性標本を作る。各ラベルについて到達文脈を選び、代表元を置いた語と各規則の右辺を代表元で置換した語の両方を採る。文脈の共有がマージを保証し、再構成文法が元の規則を模倣する。依存は Definition 2.4 の型付き細分、Definition 3.1 の再構成、Proposition 3.2 の健全性・被覆と単調性。

#### (b) 本質

右辺の語そのものを再構成するだけでは、親の代表元のクラスに接続されない。親の代表元とその右辺が**同じ文脈・同じ型**を共有する証拠が必要。一方、各非初期ラベルの代表元の証拠を、親の規則用の証拠から独立に選ぶ必然性はない。

#### (c) 模索した候補（不採用を含む）

1. **最短経路を森にそろえて証拠を再利用する（採用）。** ラベルごとに独立な最短経路を選ぶ代わりに、すべての初期ラベルから同時に幅優先探索して親規則と子の位置を一つずつ選ぶ。子の到達文脈は親の文脈から定めるため、子の代表元の証拠は親の規則の証拠と文字どおり同じになる。長さを増やさず、独立に必要な代表元の証拠を初期ラベル分だけに減らせる。
2. **初期ラベルの証拠まで規則の証拠に吸収する（不採用）。** 初期ラベルの代表元をその初期規則の展開と等しく取れば吸収できるが、最短の代表元はそのラベルから導出できるとは限らない。実際 \(S\to X\mid Y,\ X\to x,\ Y\to AA,\ A\to a\) と非空語を一型とする型付けを取ると、\(Y\) の唯一の収量は \(aa\) だが分布代表元には \(x\) を使える。\(Y\) を単独の初期ラベルとしても置くと、最短代表元はその初期規則の展開とは一致しない。この例は他の初期規則の証拠で偶然補えるので、初期ラベルの証拠が常に不可欠という反例ではない。最短代表元を規則の展開に固定するという一般の操作が正当化されない、という障害である。
3. **型付き細分から再構成文法への写像として言い切る（採用）。** 文法ホモモルフィズムとだけ書くと単項規則が見えなくなる。単項規則はクラス間の遷移ではなく同一クラスの同定として扱い、導出木への帰納を明記する。

#### (d) 推奨案（LaTeX）

定理文の \(N_{\widehat s}+R_{\widehat s}\) を、初期ラベル数 \(N_{\widehat s}^{\mathrm{init}}\) を使って強化する。現行の主張を完全に保ちたい場合には、下の末尾から元の上界が従う旨を残し、定理文を変えなくてもよい。

~~~latex
\begin{theorem}[Characteristic samples]\label{thm:charsample}
Let \(G\) generate a nonempty \(L\in\mathcal C_s\) using the four
rule forms above. Set \(\tau_*=\max(1,\tau_{\widehat s}^{\mathrm{rep}}(G))\)
and let \(N_{\widehat s}^{\mathrm{init}}\) count the initial
labels of the retained refinement. There is a characteristic sample
for \(\Wrec\) with at most \(N_{\widehat s}^{\mathrm{init}}+R_{\widehat s}\)
words of individual cost at most \((N_{\widehat s}+1)\tau_*\).
\end{theorem}
\begin{proof}
Choose shortest representatives \(\omega_{\widetilde X}\) and a
shortest-path dependency forest rooted at all initial labels, with
a rule and child position on each edge. Give roots the empty context
and form a child's context from its parent's by inserting the rule,
leaving the chosen child as the hole and filling any sibling with
its representative. Inductively each context \(\chi_{\widetilde X}\)
accepts every yield of its label: before replacing a sibling by its
equivalent representative, the insertion gives a parent yield.
The depth is at most \(N_{\widehat s}-1\), so each context has
length at most \((N_{\widehat s}-1)\tau_*\).

Observe the initial representatives and, for each rule at
\(\widetilde X\), the datum \(\chi_{\widetilde X}[w]\), with \(w\)
its right side filled by child representatives and \(\chi[w]=uwv\)
for \(\chi=(u,v)\). Putting genuine
yields in the rule first and then replacing them by equivalent
representatives shows that this datum belongs to \(L\). The datum
\(\chi_{\widetilde X}[\omega_{\widetilde X}]\) is already among
the observations: at a root it is the initial representative,
and elsewhere it is the observation of the parent edge's rule.
Thus \([w]=[\omega_{\widetilde X}]\) by their common type and
observed context, also in any allowed superset of the sample.
A binary split of \(w\), a class equality, or a literal production
simulates each binary, unit, or literal rule, respectively.
Induction on derivation trees yields coverage, because all root
classes are initial; soundness gives equality. There is at most
one observation per root and rule. Each adds at most \(2\tau_*\)
letters to its context, and even an empty datum costs at most
\((N_{\widehat s}+1)\tau_*\).
\end{proof}
~~~

#### (e) 検証

- 初期を始点とする距離は保持ラベルで有限。距離が一つ小さい親と、その辺の実際の規則・子位置を任意に選べば閉路がなく、根までの長さは最大 \(N_{\widehat s}-1\)。単項規則には兄弟がない。二項規則の両子が同じラベルでも選んだ位置を区別する。
- 各文脈は真の到達文脈という必要はなく、真正な収量をすべて受理するという帰納不変量でよい。子代表元が元の文法で導出できなくても、定義上の \(\sim_L\) で置換できる。
- 非初期ラベル \(\widetilde Y\) の参照語は親規則で全ての子を代表元に置いた観測に等しい。これによって、右辺の語と代表元がデータに含まれるのみならず、同じ切り方で観測される。空語は Definition 3.1 によりデータが非空集合なら因子であり、型も \(\widehat s\) の下で保たれる。
- 導出木の帰納の基底は文字・空規則。二項規則の左右の子代表元は規則語の因子である。単項は同じクラスで帰納の結論を転用するので、新たな単項規則は要らない。各節点で同じ証拠が任意の許容上位データに残るため、定理の量化子を保つ。
- コストは空語も1と数える。根の代表元は長さ \(\tau_*\) 以下、他の観測も \(N_{\widehat s}+1\) 倍以下。重複を落とす操作でコストが増えない。

#### (f) 長さ

定理文・証明を含め旧 1,827 字（0.50頁換算）→新 1,928 字（0.53頁換算）。ほぼ同じ長さで標本数を強化する。基準版・No. 9 のみ差替えた版・No. 8 との同時差替え版を別ディレクトリで `latexmk -pdf` により検証し、すべて全29頁、未定義参照・警告・ボックス診断なし。

#### (g) 波及

No. 8 の「特性標本＋最安の一例」という上界へそのまま入る。\(N_{\widehat s}^{\mathrm{init}}\le N_{\widehat s}\) なので主定理と付録 C の次数は変わらない。日本語版は証拠の再利用を同じ形で翻訳し、強化を採用するなら対応する表示式・英語ソースのピンを更新。既存の文脈 \(\chi_{\widetilde X}\) と代表元 \(\omega_{\widetilde X}\) を使い、文字衝突検査の既存役割は変えない。

#### (h) 価値

実際の標本構成がグラフ探索と各規則一回に整理される。特に初期記号が一つなら型固定のもとで \(N_{\widehat s}^{\mathrm{init}}\) は定数となり、文法サイズで増える全非初期ラベルの追加観測が不要になる。最短代表元を求めるアルゴリズムや計算量を主張する結果ではない。

#### (i) 計算による確認

`p11-pe-learning-check.py` は五つの有限文法を実行した。重複する子、空規則のみ、空規則と単項規則の併用、真の収量でない代表元を含む。語彙サイズ・証拠数・全上位データ数は \((4,3,2),(3,3,1),(1,1,1),(1,1,1),(2,2,1)\)。6 件の上位データすべてについて型・分布条件と、目標最長語より2文字長いところまでの再構成言語を確認。有限検査は証明の代替ではない。

### No. 10 Proposition 6.1: 乗積表による判定

#### (a) 現状の構造

命題 6.1（`prop:fibre-test`）は、乗積表と文字像から悪い冪等元を抽出し、各 $e$ の最短正名の原始根 $v_e$ について $s^{-1}(e)\subseteq v_e^+$ を積オートマトンで検査する。以下の置換は判定と証明書をともに保ち、証明書の各語長の上界を $2|\mathsf S|$ にする。

#### (b) 本質

`bad` は語の情報を用いず乗積表だけで判定できるが、悪い冪等元のファイバーの可換性は文字名を区別した検査が必要。各状態に「次に原始根のどこを読むか」の位相を割り当て、受理経路に使えるすべての辺がその位相を保存するか検査すればよい。位相を第二成分として探索する必要はない。

#### (c) 模索した候補（不採用を含む）

1. **採用：最短路木による線形長の証明書。** 各頂点への固定接頭辞 $u_p$ と目標までの短い接尾辞 $\eta_p$ を選び、各辺の標準的な経由語 $u_p a\eta_q$ だけを見る。選んだ接頭辞が木をなしていれば、頂点経由語 $u_q\eta_q$ もその辺検査の一つ。二語の長さの合同式の差と一文字の照合により、位相が一意に決まる。
2. **不採用：正名の最短語全体を周期語とみなす。** 原始根を省くと偽陽性になる。例えば $\{x,e,0\}$ で $x^2=xe=ex=e^2=e$、$0$ は吸収元とし、文字 $a,b$ を $x,0$ に送る。$e$ は悪い冪等元で、その正名は $a^j$（$j\ge2$）。最短正名 $a^2$ の冪だけを認めると $a^3$ を誤って除く。
3. **別案：No. 5 への統合。** 新しい単位元を含む $\mathsf S^\sharp$ 上の右正則作用 $p\mapsto ps(a)$ を使えば、単位元からの値が元を識別するため忠実であり、後続の命題 6.2 を前に移せば多項式時間判定はすぐ従う。ただしその証明から $|\mathsf S|$ に関する線形長の証明書を得るには別の議論が要る。入力の違い（明示表と生成作用）を読者に示すうえでも二つの証明を残す方が有益。

#### (d) 推奨案（LaTeX）

```latex
\begin{proof}
The product \(k_*\) of all table elements, in any order, contains
a factor in \(K\), so it belongs to \(K\). Hence
\(K=\mathsf S^1 k_*\mathsf S^1\), where \(\mathsf S^1\) adjoins
an identity to \(\mathsf S\) only if necessary, and Lemma~\ref{lem:bad} identifies
the bad idempotents as those outside \(K\).

In the right Cayley graph on \(\mathsf S^\sharp\), a letter \(a\)
takes \(p\) to \(ps(a)\), starting at \(\mathbf{1}_{\sharp}\).
Choose a shortest-path tree from that start; let \(u_p\) be
the word reaching \(p\) in the tree. For a bad \(e\), let
\(w_e=u_e\) and compute its primitive root \(v_e\) by testing
divisors of \(|w_e|\). By the commuting-word lemma, it suffices
to test whether every positive name of \(e\) belongs to \(v_e^+\).

For this test, retain only vertices from which \(e\) is reachable
and choose a shortest word \(\eta_p\) from each retained \(p\) to \(e\).
For each retained edge \(p\xrightarrow{a}q\), test
\(u_p a \eta_q\in v_e^+\). Every tested word
names \(e\). Its length is at most \(2|\mathsf S|\), since a
shortest prefix has length at most \(|\mathsf S|\), and each
edge target belongs to \(\mathsf S\) and has a shortest suffix
of length at most \(|\mathsf S|-1\).
If a test fails, its word and \(w_e\) are noncommuting names.

If all tests pass, the tree edge into \(q\) also tests
\(u_q \eta_q\), since that edge and its prefix can reach \(e\).
Comparing lengths gives
\(|u_q|\equiv |u_p|+1\pmod{|v_e|}\), and the letter \(a\)
in \(u_p a \eta_q\) is the next letter of the repeated root at
phase \(|u_p|\bmod |v_e|\). Thus every path from the start
to \(e\) spells an initial segment of the repeated root and
ends at phase zero (because \(u_e\in v_e^+\)).
It is nonempty, so it spells a positive power of \(v_e\).
All searches, table operations and word tests take polynomial
time, and checking all bad idempotents decides \textup{(F)}.
\end{proof}
```

#### (e) 検証

- $k_*\in K$ は少なくとも一つ $K$ の元を掛けていることと両側イデアル性から従う。$\mathsf S^1 k_*\mathsf S^1$ は $K$ の部分集合で、空でない両側イデアルなので最小性により一致。
- 正の各要素は全射性により開始状態から到達可能。最短路木を作るので、任意の非開始頂点 $q$ のラベル語 $u_q$ は親の語と木の辺のラベルの連結になる。$q$ が目標へ到達可能ならその親も到達可能。新単位元には辺が入らないので、$q=e$ の場合を含め、各辺の終点に木の辺がある。
- すべての試験語 $u_p a\eta_q$ は実際に $e$ に到達する正語。$q\in\mathsf S$ からの最短接尾辞は $\mathsf S$ の内側だけを通るので $|\mathsf S|-1$ 以下。従って反例の上界は $2|\mathsf S|$。最短名の原始根の冪でないことと最短名と非可換であることは、本文が引用する可換語の補題の同値そのもの。
- 根の長さによる合同式を引くと、各辺で整合する位相が得られる。初期位相は空接頭辞により0、受理点の位相は $u_e=w_e\in v_e^+$ により0。任意の受理経路に帰納的に同じ位相を割り当てれば、経路で実際に読んだ語も非空の根の冪。最短接尾辞は辺テストの証明書の短さのためで、正しさ自体には任意の選択でよい。

#### (f) 長さ

証明環境のみ：空白を除く 1,371 → 1,600 文字。英文 TeX 総計 106,210 文字に対する 29 頁比例で 0.374 → 0.437 頁（約 0.062 頁増）。短さではなく証明書上界の改善を優先した案。一時コピー上の実ビルドは、基準・No. 5 単独・No. 10 単独・両方採用がいずれも英文29頁。いずれも最終ログに警告・未定義参照・はみ出しなし。原稿への変更は未保存。

#### (g) 波及

命題の文言（多項式長）はそのままでもよく、括弧で各語長 $\le 2|\mathsf S|$ と強めることもできる。付録 C の次数・学習定理に影響なし。日本語版には位相差の一行を必ず入れる。接頭辞 $u_p$、接尾辞 $\eta_p$ はこの証明だけの添字付きの語。根 $v_e$ と衝突しない。$\eta$ の尺度添字としての用法は付録 B 内だけに閉じているが、別の字を要求するならここを $\eta_p^{(e)}$ とし、位相の記号は導入しない。

#### (h) 価値

最短の反例を積グラフで探索する代わりに、文字像が導く一辺ごとに検査できる、一般の決定性ラベル付きグラフの証明になる。特に最短反例の保証を二次から線形に下げる。積オートマトンの方が短い場合でも、付加価値を重視して採用可能。

#### (i) 計算による確認

`p11-pe-diagnostics.py` で、20,926 個の生成作用のリストから 72,728 件の悪い冪等元ファイバーを取り出し、従来の積検査と辺検査の判定を比較した。全件一致。辺検査が返した非可換正名・語長上界は全件で直接検査し、この範囲では返された経由語の最大長は 16 だった。これは上界の証明の代わりではない。

### No. 11 Theorem 5.2: 同値の組み立て

#### (a) 現状の構造

定理 B の (i) は (F)、(ii) は同型・同分布の代表元厚みの一様多項式上界、(iii) は正例学習の証拠費用の一様多項式上界。現稿の冒頭で (ii)⇒(iii) と (iii)⇒(i) および直接の (ii)⇒(i) を処理し、(i)⇒(ii) を §5.1–5.4 に委ねる。末尾で元の語への移送、空語、費用指数を確認する。

#### (b) 本質

最短の代表元は文法の最短同型導出と一般には違う。両者をつなぐのは、型を保存したリテラル追加（補題 `lem:augment`）と、既知の文脈一つで受理された同型語は全分布が同じになるという性質である。下界で空の外部文脈を使えるのは**初期**ラベルだからであり、任意のラベルで代表元がもとの文法の生成語になるとは述べない。

#### (c) 模索した候補（不採用を含む）

1. **負方向をまとめ、正方向を一本道にする（採用）**。定理 4.2 の一組の族が、(ii) と (iii) を同時に否定すると先に示す。つぎに (i)⇒(ii) の4段の組合せ論を順序だけ述べ、(ii)⇒(iii) を代表元の構成後に置く。「学習器の証明を使わない上界」と「学習への変換」が明確に分かれる。
2. **論理的に最短の三角形だけを残す： (i)⇒(ii)⇒(iii)⇒(i)**。正しいが、指数の障害が代表元の段階で既に起きるという直接の説明を落とす。主定理の意味を「通常の厚みによる代表元厚みの制御」と読ませるため不採用。
3. **空語を最後に別ラベルへ入れ直す**。極端に短くはならず、元の規則数に対する特性標本定理の適用対象が曖昧になりうる。代表元の移送だけを行って、陽性でない型は定義上 \(\lambda\) で代表できると述べれば足りる。

#### (d) 推奨案（LaTeX）

定理文をそのまま残し、後続の証明概観を以下に置き換える。小節見出し・ラベルは保持：

```latex
If \textup{(F)} fails, Theorem~\ref{thm:fibre-lower} gives targets
with presentations of size and ordinary thickness \(O(n)\)
whose characteristic samples and semantic locks contain a word
of length \(\Omega(2^n)\). Thus (iii) fails. The same word is
the only sentence of its type in the larger target. A representative
of its type at an initial label deriving it must be accepted in
the empty context, so it is that word. Normalization preserves
the initial yields with polynomial size and thickness, so (ii)
fails as well.

Assume henceforth \textup{(F)}. We prove (ii) in four steps.
First we shorten powers of one letter when replacing some of its
occurrences forces the type into the minimal ideal. Next we pass
to aligned blocks, so every aligned name of an outside idempotent
is a power of a single block of that type. We then shorten yields
of outside types and read their short representatives back as words.
Finally we use those representatives to shorten yields of types
in the minimal ideal.
```

最小イデアルの命題の直後は、次の段落にする：

```latex
\paragraph{Completion of the proof of Theorem~\ref{thm:fibre-upper}.}
Proposition~\ref{prop:minimum-reduction} gives, together with the
preceding step, a short representative for every realized positive
type in the positive grammar. This form preserves positive yields
at the old labels; their positive distributions are unchanged by
separating off \(\lambda\), since no positive word can occur in
\(\lambda\). A retained empty type has representative \(\lambda\)
itself. This proves (ii) for the original normalized grammar.

For (ii)\(\Rightarrow\)(iii), normalize an arbitrary presentation
as in Section~\ref{sec:model}. Theorem~\ref{thm:charsample} then
bounds the sample cost by a quadratic in the normalized size
times its representative thickness (counting \(\lambda\) as one).
Proposition~\ref{prop:text-learner} then adds only one repetition of a cheapest sample element. In the
original parameters, with \(\Gamma=\|G\|+\tau_G+2\), the two
costs are \(O(\Gamma^{4d_s+4})\), where
\(d_s=O(\log^2(|\mathsf S|+2))\) by Appendix~\ref{app:degree}.
\qed
```

#### (e) 検証

1. 負の証拠量方向は定理 `thm:fibre-lower` が (iii) の存在量化を直接破る。特定の \(\Wrec\) だけに対する下界ではない。
2. 元の下界文法の左辺（初期ラベル）・正例・型は正規化後も保存される。系の指数例と正規化の多項式増加を比較すれば、\(\|G\|,\tau_G\) のどの固定多項式でも \(2^n\) に届かない。空文脈で代表元が目標言語の元であることを保証する。
3. (i)⇒(ii) は純粋語（補題 `lem:fibre-sentinels`、閾値は `lem:algebraic` による）→スライス→外側→最小イデアルの順。\(K\) 内の型は外側代表元が揃った後にのみ処理する。各段の量的評価を元の証明から落としていない。
4. 旧の保持された正型ラベルでは、正の部分木を含む成功導出を選べる。空の兄弟を消してもその部分木は残る。正の語が任意の文脈で受理されるかどうかは、空文 \(\lambda\) を言語から除いても変わらない。逆に空型は \(\mathbf{1}_{\sharp}\) にあり、唯一の名前は \(\lambda\)。目標が \(\{\lambda\}\) のときは後者だけ。
5. 定義の上界は任意表示に対して必要なので、(ii) を正規化済み入力に適用する前に正規化の多項式増加を使う。特性標本の見積りは規則数・ラベル数の積で \(O(\|G\|^2)\)、ロックは最安の語1回を加えるだけ。次数は Appendix C で元表示に戻した値を明示する。

#### (f) 長さ

定理文を共通として除き、冒頭の同値の組み立て・概観と末尾の完成段落のみ比較。空白を除く TeX 文字数は 2,217 → 1,771（20.1% 短縮）。入力展開後の 106,210 字を29頁として 0.61 → 0.48 頁換算。実コンパイルなし。

#### (g) 波及

主張、定理番号、学習器、Appendix C の次数は不変。他の提案で次数が変わるときだけ末尾の指数表記を調整する。日本語版では (ii)⇒(iii) の段落を末尾へ移動し、空語用ラベルが不要な理由を対応させる。新記号なし。記号検査と日英の参照・数式照合は採用後に実行。

#### (h) 価値

「どの側から見ても同じ境界」「学習理論以前の組合せ論が厚みの差を説明する」が読み分けられる。証明概観が定義前の補助用語に依存しない。圧縮よりも、空語の移送と負方向の量化子が追いやすくなる点が利点。

#### (i) 計算による確認

`p11-pe-11-check.py`。2個の葉ラベルと1個の親ラベルの有限非巡回文法を16,384個列挙し、空枝の省略で各ラベルの正の型付き生成語と、成功導出に残る正型ラベルを保存することを検査した。型は \(U_1\) のマーカー有無。正の因子の全分布が空文を除く前後で変わらないこと、および目標が空語だけの文法が423個あることも確認した。有限の回帰検査であり、同値の証明は(d)–(e)による。

## 3. 横断的な提案

### 縮約と境界への道を分離する

高さ \(h\) の二分木には \(2^{h-1}\) 枚の葉がありうる。縮約を共通化するなら高さと幅を別々に制御する必要がある。以下の二段の補題で No. 1・2・6・7 の共通部分を抽出できる。

~~~latex
\begin{lemma}[Contraction and bounded frontiers]
In any nonempty family of parse trees, take a parse minimizing
(length, number of nodes). If replacing an ancestor by a proper
descendant of equal label and tag stays in the family, then a path
has no repeat of a label and tag. Thus at most \(M\) different
tags per label on a path imply at most \(NM\) label nodes.

In a binary tree, retain an ancestor-closed set of \(J>0\) nodes
with \(j\) leaves. If each retained leaf has full original yield
length at most \(T_{\rm end}\), and each omitted child subtree
at a retained internal node has length at most \(T_{\rm side}\),
the full yield has length at most \(JT_{\rm side}+jT_{\rm end}\).
\end{lemma}
\begin{proof}
The descendant replacement cannot increase length and removes
nodes. For the second claim, the full subtrees of retained leaves
and the omitted child subtrees at internal nodes partition the
original yield. Each retained internal node has a retained child
and hence at most one omitted child.
\end{proof}
~~~

- **No. 1:** タグなし（純粋収量を保つ）。\(j\) 個の最小の印までの道の和集合は高々 \(jN\) 節点。印が \(2t\)、外枝が \(t\) 以下なので \(j(N+2)t\)。印がゼロの場合は直接 \(t\)。
- **No. 2:** タグは印集合と長さ剰余。印集合は一本の道では入れ子なので高々 \(m_0+1\) 個。各深さの非印付き長節点は下の相殺で数える。長い節点を全て取り、短い境界子まで保持した木に後半を使える。
- **No. 6:** タグは型。片の最初のブロックを含む葉への道を保持するだけで、外枝を一つの片の内部に閉じ込められる。複数文字を出すリテラル葉も短い。
- **No. 7:** タグは型。左作用による交換で各深さの長い節点の個数を抑え、長い節点と短い境界子を保持する。

共通化しても、タグが等しいだけで置換可能になるとは仮定しない。例えば No. 2 のリテラル端は剰余だけでは保存されず、印が必要。局所証明ごとに短く述べられるため、一時組込みでは共通補題そのものは追加せず、対応する議論を各箇所で残した。

### 釣り合う区間

~~~latex
\begin{lemma}[Balanced interval]
Let \(H\) be a finite group, and \(a_1,\ldots,a_h\) and
\(b_1,\ldots,b_h\) two sequences in \(H\) with \(h\ge |H|\).
Some \(0\le i<j\le h\) satisfy
\(a_{i+1}\cdots a_j=b_{i+1}\cdots b_j\).
\end{lemma}
\begin{proof}
Let \(A_i=a_1\cdots a_i\) and \(B_i=b_1\cdots b_i\), including
empty products. Two of the \(h+1\) elements \(B_iA_i^{-1}\)
coincide. For \(i<j\), multiply the equality on the left by
\(B_i^{-1}\) and on the right by \(A_j\). This gives
\(A_i^{-1}A_j=B_i^{-1}B_j\), the required interval equality.
\end{proof}
~~~

No. 1 は旧寄与がすべて群単位元、No. 2 は \(\mathbb Z/\Delta\mathbb Z\) で旧寄与がゼロの場合。No. 7 は右延長と可換する左作用版で、個々の隙間の群座標を計算し直さない。共通化するのは相殺そのものであり、実際の部分木・リテラル境界・固定アンカーが保たれる理由は削らない。非可換な場合、逆順の比 \(A_i^{-1}B_i\) を選ぶと同じ区間等式は一般には導けない。

### 定理 5.2 の上界の再設計

推奨順序は **混合区間が最小イデアルに入る → 純粋語の周期評価 → 一段のブロック読み → 外側を接頭型で切る → 内側を左作用で処理 → 証拠へ**。因子化森を外せるのは、一般の因子化定理を改良したからではなく、(F) の下では同型接頭辞の間に一種類のブロックしか置けないからである。No. 2 の復号を No. 6 の末尾に置けば、積を二段作る動機づけも不要になる。

Lemma 5.1(ii) も、同型接頭辞という No. 6 と共通の道具で直接示せる。(i) の可換性からの左消去も明記する。閾値・補題文は変えない。

~~~latex
In (i), commutativity of \(w_1\) and \(w_1w_2\) gives
\(w_1w_1w_2=w_1w_2w_1\). Cancel the first \(w_1\).
The two words are powers of a common word, and their types
are idempotents of one finite cyclic semigroup, so \(f=e\).

(ii) Record the prefix product just after each nonunit factor.
There are more such products than elements of \(\mathsf S\),
so two agree, say \(p=px\). The intervening product \(x\)
contains a nonunit and is a nonunit, since in a finite monoid
both factors of a unit are units. An idempotent power \(x^m\)
differs from \(e\) and is fixed by \(e\) on both sides.
By (i), \(x^m\in K\). Now \(p=px^m\in eKe\), and
multiplying by the remaining factors stays in \(eKe\).
~~~

No. 6 では接頭型が外側なので間の型の冪等冪も外側、Lemma 5.1(ii) では間の積が**非単元**なのでその冪等冪が内側。この正反対の帰結を同じ式 \(p=px^m\) から読める。

次数は、一段積で \(\Gamma_0=O(\Gamma^3)\)（旧 \(O(\Gamma^4)\)）。純粋語の \(d_s\) は変えず、外側・内側の高さ要因を各 \(O(\Gamma)\) 残すので、代表元は \(O(\Gamma^{3d_s+2})\)、証拠は \(O(\Gamma^{3d_s+4})\)。更新するなら Appendix C と本文末尾を同期する。

### 推定と実測

入力を展開した基準原稿全体の分母は非空白 **106,210文字**。比較範囲をそろえ、上界の鎖（Lemma 5.1、付録B、§5.2、§5.3、Prop. 5.4、完成段落。主定理の文と純粋語補題の文を除く）は **33,383 → 22,169文字（9.12 → 6.05頁換算）**。範囲の取り方が違うため、依頼文の約8.8頁と一致は要求しない。付録Bそのものは **16,442 → 8,951文字（4.49 → 2.44頁換算）**。

全11案と周辺の参照・次数だけを反映した一時コピーは **106,210 → 90,508文字（約14.8%減、24.71頁換算）**。同じ設定で英文を `latexmk -pdf` にかけ、**29 → 25頁**を実測。Appendix A の開始は22→20頁。最終ログに未定義参照・警告・はみ出しなし。横断補題の新設、Lemma 5.1 の別案、3文字困難性の追記はこの計測に含めない。既存の参考文献は全て残して計測した。

再現: このフォルダの `build_preview.py` に基準版の論文11ディレクトリと未作成の一時出力ディレクトリを渡し、その一時ディレクトリで `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` を実行する。基準の資料と main は書き換えない。

## 4. 新しく導入する記号の一覧と衝突の確認

| 範囲 | 記号と役割 |
|---|---|
| No. 1 | \(r_{\mathsf S}=|\mathsf S|!\) は符号の指数 \(r\) と区別。\(t\) は境界長さに限る。 |
| No. 2 | \(b_{\rm in},b_{\rm out},\Delta\) は既存の役割のまま。専用 \(X_y,\Delta'\) を除く。 |
| No. 3–4 | \(x_{\rm tok},y_{\rm tok}\) は比較語のトークン列。\(d'\) はこの証明の語根長さ。外側 \((u,v)\) と切断記号は維持。 |
| No. 5 | \(d,m\) は局所のブロック数・冪等指数。\(\mathcal Q,x_1,x_2\) は維持し、補助半群 \(\mathsf S_0\) は消える。 |
| No. 6 | \(p_i\) は既存の型 \(p\) の接頭境界添字。 |
| No. 7 | \(\upsilon,\upsilon_m,\xi_0,k'_m\) は左作用、固定した列、新接頭型。番兵の \(g\) と分離。 |
| No. 8–9 | \(\mathrm{cost}(\sigma)\) は既存費用の局所表記、\(N_{\widehat s}^{\rm init}\) は既存 \(N_{\widehat s}\) の初期ラベル部分。 |
| No. 10 | \(u_p,\eta_p\) は最短の接頭辞と接尾辞。原始根 \(v_e\) を維持。尺度の \(\eta\) は別の節。 |
| No. 11 | 追加なし。定理文と量化子は維持。 |

横断補題の \(M,J,j,T_{\rm end},T_{\rm side},A_i,B_i\) は全て局所記号。採用時には日英の記号検査・英語ソースの固定値を更新する。特に旧記号 \(\mathsf S_0,\Delta'\) を必須とする検査は新しい案に合わせる。今回それらは未変更。

## 5. 未解決の点・確信のもてない点

- 11件の調査は完了。採否は別判断で、原稿・和訳・PDFの更新や main への反映は行っていない。
- 多尺度の符号と構文木の交換を全廃する純粋語の短縮証明は得ていない。No. 1 は周期の論理を一本化したが、\(d_s\) の最適化は主張しない。
- 三文字固定の NL 困難性は No. 5 の別案。二文字固定への拡張は未調査。No. 9 と No. 10 は定量的な強化を優先しており、純粋な頁数優先なら現行版を残してよい。
- 一時組込みのビルドは配置と参照の検査。日英改稿や形式検証ではない。有限検査の成功も、一般証明とは区別した。

## 6. 作業ログ

- 初回: 基準と11件の調査枠を登録。

- No. 1: 正の指数に限定した全分布周期と、尺度・交換の圧縮案。有限検査通過。

- No. 2: 出口状態に末尾を保持して文法積を一段に削減。次数を 3d_s+4 に改善。

- No. 6: 接頭型の最終出現へ飛ぶ貪欲分割を証明。因子化森を不要にし、片数を 2|S|+1 に削減。

- No. 7: 非可換な最小イデアルの区間交換を、右延長と可換する左作用で短く証明。

- No. 11: 負方向を共通証人に統合し、空語用の追加ラベルを要しない等価性の組み立てを作成。

- No. 3: 左右の切断をトークンの内外による二分へ統合。物理コードの交換を有限検査。

- No. 4: 最長共通接頭辞と同じ完全タスクをまとめて除く帰納法。

- No. 5: 等長帰還語の鳩の巣へ逆向きを圧縮。別案に3文字の困難性。

- No. 10: 最短路木の位相で乗積表の反例長を線形に強化。

- No. 9: 到達文脈を森にそろえ、非初期ラベルの代表元観測を親規則と共用。

- No. 8: 標本到着後の再構成の有無で収束を証明し、残る再構成は高々2回。

- 最終: 横断補題と全案の英文プレビューを検証。集約版は警告なし25頁。基準 main を変更していないことを確認。

- 校閲: 要約の数式区切りを修正（証明案・測定結果に変更なし）。

- 再現スクリプト: 末尾の余分な空行を整理。プレビュー内容・検証結果に変更なし。
