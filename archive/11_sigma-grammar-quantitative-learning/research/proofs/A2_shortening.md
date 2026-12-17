# A2 — Shortening theorem for additive sized Σ-algebras (status: CHECKED-LOCAL)

Setting (A1). Yoshinaka (2015) signature with finitely many sorts, operations of rank <= r_Σ,
total; sizes |.|_o : O_o -> N with strict additivity |f(x_1..x_k)| = c_f + Σ|x_i|, c_f >= 0.
Typing: finite many-sorted algebra B and a homomorphism h : O -> B (on OBJECTS, not derivations).
G: grammar; theta = max_X min |L_G(X)|; tau = max over realized (X,p) of min size; mu = #realized pairs;
C = max c over rules of G; r = max rank of rules of G (>=1).

Cancellation number kappa_D(B): 1 + sup #holes of fully sensitive switch configurations
(linear polynomials of B, each variable once, bases/alternatives in D_o = h(objects f(x) with rank f >= 1)).

Theorem. If kappa = kappa_D(B) < inf and T = C + r*theta then
    tau <= T + (kappa-1) * mu * (C + (r-1) T).

Proof skeleton (full proof in main.tex, Thm `thm:shorten`):
1. Choose derivation minimizing (object size, #nodes) lexicographically -- handles c_f = 0 (unit/empty rules).
2. |x_u| = sum of c over subtree(u) (additivity), hence monotone along paths.
3. Paths: same (nonterminal,type) on ancestor/descendant -> replace -> size not larger, nodes fewer. => <= mu nodes.
4. Big nodes (size > T) are ancestor closed; a rank-0 node has size <= C <= T, so big nodes have rank >= 1.
5. Antichain of >= kappa big nodes: alternatives w_v = f_v(minimal children), |w_v| <= T; config not fully sensitive -> strictly smaller object of same type. Contradiction.
6. Counting: |x| <= C|B| + ((r-1)|B|+1) T, |B| <= (kappa-1) mu.

Checks done: r=0 (all constants, tau <= C), kappa=1 (gives tau <= T), zero-cost rules (step 1/3),
recovery of paper 10 thm:cancel with C=1 (identical formula).
Not yet independently audited.
