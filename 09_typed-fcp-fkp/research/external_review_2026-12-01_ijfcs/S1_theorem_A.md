# S1 — Theorem A
判定：成立。新しい定理の総長部分に独立した証明を付けるべき。

- L653–669: 右消去則により R'T°=RT° iff R'=R。T≠T°より RT≠w。capture 条件成立。
- L632–650: 到達文脈 (p,q) で pK_Bq⊆L'。q=q₀T とし、x∈K_B^{▷◁} だが pxq₀T°∉L' なので e∈K_B が存在し peq₀T°∉L'。capture の一意性と左右消去で e=x。
- L672–700: 最小ノード数の木で同一非終端が祖先・子孫に反復すれば、非空の周辺語なら pumping で無限、空なら縮約。切断を跨ぐノードは一本の経路で相異なる非終端、したがって高々 |N|。各 RHS の終端・左側部分木で R を覆い、ρ|N|max(κ,1)≥|R|。T=ε,R≠ε では根が捕捉され κ≥|R| かつ ρ≥1, |N|≥1。R=ε は自明。
- L597–621: 型付きと非型付きの SPP 条件は production ごとに同値、初期ラベルの K_S⊆L' も同値。文法・核・尺度を変えず適用可能。
- L1021–1027, L1050–1055: q を相異なる chain productions の RHS 長合計とすれば |R|≤q max(κ,1)。有限言語かつ非空 alphabet では ∅^{▷◁}=∅（任意の x に十分長い文脈を選ぶ）。L' は z を含むので SPP の全核集合が空は不可能。κ=0 でも少なくとも核一語の +1 が計上される。従って Λ≥q+max(κ,1)≥2√|R|。T=ε では根の核寄与 |R|+1≥2√|R|。R=ε は非負性で終了。

## I01 GAP (L149–156, 1036–1055)
定理Aは一般 gap 定理の仮定（ideal と context presentation）を満たさない場合にも成立するが、その定理の statement だけからは出ない。以下を L700 の後に挿入し A と Prop 6.3/Thm 6.4 から参照。証明は上記の q 議論。非空 kernel *set* と nonempty word の区別を明示。

~~~latex
\\begin{corollary}[Total length under capture]\\label{cor:capture-total}
Under the hypotheses of Theorem~\\ref{thm:general-lower}, every kernel
presentation of $L'$, untyped or typed under any observer, has total
length at least $2\\sqrt{|R|}$.
\\end{corollary}
\\begin{proof}
By Lemma~\\ref{lem:reduction} it suffices to treat the untyped case.
If $R=\\eps$ the claim is trivial. If $T=\\eps$, capture at the root
gives a kernel word $R$, whose contribution is $|R|+1\\ge2\\sqrt{|R|}$.
Otherwise let $q$ be the sum of RHS lengths of the distinct chain
productions in the proof of Theorem~\\ref{thm:general-lower}.
Then $|R|\\le q\\max(\\kappa,1)$. Some kernel set is nonempty, since
$L'$ is finite and contains $z$ and $\\emptyset\\RL=\\emptyset$.
Thus the total length is at least $q+\\max(\\kappa,1)\\ge2\\sqrt{|R|}$.
\\end{proof}
~~~

## I02 MINOR (L680–682, 1025–1027)
T=ε の積の証明に ρ≥1 を一言補う。some kernel is nonempty を at least one kernel set is nonempty と明確にする。Lean の新系は未実行。