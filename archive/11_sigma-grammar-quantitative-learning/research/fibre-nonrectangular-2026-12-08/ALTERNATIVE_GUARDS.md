# Two further sufficient tests for the nonrectangular minimum

Neither result assumes global factorability of the used reset transitions. Neither proves the unconditional nine-element classification.

## 1. Neutral short exits between a fixed pair of sentinels

**PROVED.** Let \(a\) have monoid identity type. In a shortest pure derivation of a reachable label \(A\), fix an idempotent \(k\) of the minimum ideal. As before call a node heavy if its yield is longer than the ordinary thickness \(T\), and take the minimal heavy nodes as seeds. Suppose:

1. Every seed label has a short (length \(\le T\)) yield of exact type \(k\).
2. Every heavy label has some short yield \(w\) satisfying \(k\,s(w)\,k=k\).

Then \(A\)'s pure yield has a polynomially short pure distribution representative. Here the short ordinary exits need not have the same type. It suffices that these hypotheses hold in the chosen parse. No group projection of the minimal ideal is needed.

To prove it, use the [sentinel proof](../fibre-sentinels-2026-12-08/SENTINEL_LEMMA.md), using base seeds directly as its marked objects. They already have polynomial length, bounded spacings as in its §1, and all have a short exact-type-\(k\) substitute. For each chosen pair let \(\omega\) be that substitute. Every factor \(\omega a^r\) or \(a^r\omega\) has type \(k\), and \(\omega a^g\omega\) has type \(k^2=k\), so the gcd and gap-collapse identities hold without any extra guards. In the borrow comparison of its §3 use the hypothesized neutral exit \(w\) at the middle label. The two compared factors then have type \(k\) (one from \(k\,s(w)\,k=k\), the other from \(k^3=k\)); moving or removing external powers of \(a\) changes neither raw type. Thus the borrowed codes, their values, and the entire counting argument apply. At no point do we require \(\omega u\omega\) to have type \(k\) for arbitrary \(u\). Marked extreme seeds and short outer context are just as before. This proves the claim.

For the nine-element benchmark \(P=\begin{pmatrix}1&1\\1&\gamma\end{pmatrix}\), use \(k=s(b)\). Both \(b\) and \(c\) are neutral between these sentinels, but \(cc\) is not. Thus an arbitrarily shaped pure parse whose seed labels admit \(b\), and whose other heavy labels admit either \(b\) or \(c\), meets this condition even if the full language uses all four reset pairs. This is not a claim that every heavy label must have such an exit.

## 2. Localize factorability in a short accepting context

**PROVED.** Let \(S=K^1\) as in the [prior local sandwich theorem](../fibre-sentinels-2026-12-08/LOCAL_SANDWICH.md), with exactly one unit letter \(a\). Suppose that for each relevant reachable label with a unit yield \(a^n\), some accepting derivational context \((p,q)\) of polynomial length has the following property: the slice
\[
 L_{p,q}=\{v:p v q\in L\}
\]
has a factorable sandwich matrix on its used consecutive reset pairs. Then these unit operands have polynomially short pure distribution representatives in the **original** language. The condition does not require the used pairs of all of \(L\) to factor.

The slice is substitutable for the same typing: a shared slice context translates to a shared raw context, and raw distribution equality implies slice equality. It has a polynomial-size grammar of polynomial thickness even though \(|p|+|q|\) is not constant. Use the regular transducer that checks and erases the fixed beginning \(p\) and end \(q\) and emits the positive untrimmed interior. For each state pair a productive preimage either has bounded literal length (bounded by \(|p|+|q|\)) or has specified literal ends and at least one interior marked letter when output must be positive. In a shortest marked skeleton, contract repeats of a nonterminal with the same descendant mark set; the skeleton has \(O(N(|p|+|q|+1))\) nodes, where \(N\) is the raw binary grammar size. Unmarked branches can take ordinary short yields, preserving any forced empty gaps and adjacency of the literal end marks. Thus the ordinary thickness of every live positive-output cell is polynomial in the original thickness and in the context length. The grammar product, positive-output elimination and trimming are all polynomial. In the actual derivational occurrence \(pa^nq\), the operand itself spans a pure positive-output cell, since the deletion is complete at its left boundary and starts only after its right boundary.

Apply the older local cochain theorem to this slice. A same-type short representative from its positive-output cell is accepted in the empty slice context, so it shares the **original** accepting context \((p,q)\) with \(a^n\). Typed substitutability therefore gives equality of full raw distributions, not just equality inside the slice. The prior arbitrary-minimum width reduction then deals with the bottom types once all the unit labels are covered. This is a target-relative localization, not a new calibration needed by the learning algorithm.
