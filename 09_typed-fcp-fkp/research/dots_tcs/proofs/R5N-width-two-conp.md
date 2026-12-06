# R5N: exact robust witness verification is coNP-complete at width two

**First complete argument; checkpoint before adversarial check.** Literal Dual at rank 1, width bound 2 (all labels of size at most 2). Explicit finite target consists only of length-2 words over an indexed alphabet allowed to grow. Verification is coNP-complete for each finite fixed grace even when W is all target words except one, contains a fresh-letter forced-reset marker, and every hypothesis is sound. Not a fixed-alphabet claim or a minimum-witness lower bound.

Use R5-joint-role-formula.md: at every positive stage, pool alphabet equals observed alphabet; output is sound, contains all observed words, and is semantically unchanged on any already accepted word. At full alphabet ab is generated iff some intersection Q of one or two exposed side neighborhoods has b in Q subset N+(a), or a in Q subset N-(b).

## Literal 3SAT construction

Start from nonempty 3CNF clauses with no tautological clauses (drop tautological clauses; handle trivial cases separately). Use a distinct symbol x_l per signed literal, both signs for each variable. Let X be the set of literal symbols. Let u,v,g,b,h,t,z,j,k be nine further distinct symbols. For each literal l use a poison p_l, and for each unordered pair {l,m} of distinct, nonopposite literals use a poison p_lm; Z is the set of all poisons. For each clause i use a symbol c_i. All groups of symbols are disjoint.

Target L consists of exactly:
- designated edge q=uv, marker jk;
- g x_l for every signed literal;
- b u and b h, plus v z;
- p z and t p for every p in Z;
- x_l v and x_l p_l for every literal;
- x_l p_lm and x_m p_lm for every nonopposite pair;
- x_l c_i for each incidence of literal l in clause i.
Set W=L minus {uv}, which covers the whole alphabet.

## Satisfying assignment gives a counterexample

Let P contain all baseline words jk,gx_l,bu,bh,vz,pz,tp. Include x_l p_l for each true literal, and all x_l c_i of true literals in each clause. P covers the alphabet. Put jk last to force a reset and reach H(P,P). No u-left or v-right role is exposed. The only exposed neighborhoods containing v are N+(x_l) for true l and N^-(z)={v} union Z. Each contains a poison singly. Two true literal neighborhoods share p_lm since they are nonopposite. Intersecting one with N^-(z) retains its p_l. Thus no width-two intersection lies within N+(u)={v} and contains v. The only exposed neighborhood containing u is N+(b)={u,h}; h is not in N^-(v)={u} union X. Hence uv is omitted by both orientations.

Every other target edge is generated. Baseline words are in P. Edges x_l p with poison endpoints use the exposed right role p provided by tp. Edges x_l c_i use the exposed right role c_i provided by a true literal. All x_l v use left operand neighborhood N+(g)=X, with terminal right padding v: X is contained in N^-(v) but does not contain u. Thus H(P,P)=W. Append W as accepted positives, pad by any finite number of repeats, then present uv to complete the text.

## Counterexample gives a satisfying assignment

Every bad state after W exposure generates exactly W, since it is sound and contains the observations. Its observed/pool alphabet is full. Each clause symbol c_i occurs only as the second symbol of an incidence edge, hence some x_l c_i is in the pool. Both signs of a variable cannot be active in the left role: their neighborhoods intersect in exactly {v}, since they share neither poison nor clause (no tautologies). This intersection would generate uv with terminal u, a contradiction. The active literal signs consistently hit every clause, and extend to a satisfying assignment.

Construction has polynomial length including indexed symbols. coNP membership uses short bad traces (or guessing the marked pool). The target has a strong rank-one singleton-context presentation already with terminal-only rules for the empty-context nonterminal. At width one the same marked length-two verification regime is polynomial. Do not infer a Sigma_2-hardness result for minimization.

Next: adversarial finite verification against the literal grammar, and independent rederivation of prior six-letter coding.
