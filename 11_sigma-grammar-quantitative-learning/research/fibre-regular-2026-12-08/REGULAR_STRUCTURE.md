# The regular part of the fibre condition

**Structural lemma (PROVED).** Let $s:\Sigma^+\twoheadrightarrow S$ be an onto typing into a finite semigroup and let $K$ be its minimal ideal. Suppose (F) holds: for every idempotent $e$ such that $eSe$ is not a group, the positive fibre $s^{-1}(e)$ is commutative. The regular $\mathcal J$-classes outside $K$ are pairwise incomparable in the $\mathcal J$-order. In particular, if $S$ is regular, each of them is a maximal $\mathcal J$-class.

If $S$ is regular, F is equivalent to both of the following:

1. The nonminimal $\mathcal J$-classes are pairwise incomparable, so $S/K$ is a zero-direct union of their completely $0$-simple principal factors.
2. Each such factor is Brandt, and the letters mapped to its nonzero part form a simple directed cycle on the Brandt vertices, with one letter per edge.

For $S=K$ the conditions are vacuous. This lemma makes **no group assumption on $K$**. The learning upper bound in the companion note does need that assumption.

## Proof

An idempotent is bad exactly when it lies outside $K$. For $e\in K$, the finite minimal ideal is completely simple, and $eSe=eKe$: inclusion into $K$ gives $eSe\subseteq eKe$ since every $exe\in K$ is fixed by multiplication by $e$ on both sides, and the converse is immediate. The latter local monoid is a group. If $e\notin K$, then $exe\in K$ for any $x\in K$ is not invertible in $eSe$, because $K$ is an ideal and its product with an alleged inverse cannot yield $e$. Here and below, we use the standard finite principal-factor form of [Rees's theorem](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-semigroups/ABEEC02B15456DF7AF1ACF6F838A4A33).

If bad $e$ lies strictly below an idempotent $f$ in the natural order ($ef=fe=e$, $e\ne f$), take positive words $u,v$ of types $e,f$. Both $u$ and $uv$ are of type $e$. Their commutation would give $uv=vu$ by left cancellation. Commuting positive words are powers of a common word $w$, but if $s(w)^i=e$ and $s(w)^j=f$ are idempotent, then taking exponent $ij$ gives $e=f$. Thus such $e,f$ cannot occur under F.

This also rules out strict comparisons of regular $\mathcal J$-classes outside $K$. In fact let idempotents $e,f$ lie in distinct classes with $J_e<J_f$, and express $e=x f y$ with $x,y\in S^1$. Put $A=e x f$, $B=f y e$. Then $AB=e$, $BA=g$ is idempotent and $fg=gf=g$. The relation $e=A g B$ and $g=B e A$ puts $g$ in the same $\mathcal J$-class as $e$, so $g$ is bad and is strictly below $f$ in the natural order. This contradicts the previous paragraph. This argument does not say that a regular class cannot be below a **nonregular** class.

If $S$ is regular, every $\mathcal J$-class contains an idempotent. Thus each class outside $K$ is maximal, and any product between two different classes outside $K$ must enter $K$. Each principal factor outside $K$ is completely $0$-simple; different factors of $S/K$ meet only at zero and cross-products are zero. These facts give (1).

Any positive word of type $x\in J\ne K$ uses only letters with type in $J$: every letter's type must be above $x$ in the $\mathcal J$-preorder, and $J$ is maximal. Conversely the restriction of the typing to these letters reaches each nonzero element of the factor $J^0=J\cup\{0\}$. For purposes of applying the **algebraic** Rees classification from the [previous checkpoint](../fibre-necessity-2026-12-08/REES_BOUNDARY.md), we may append one letter named zero to this restricted alphabet so the map is onto $J^0$. This does not change any nonzero fibre in the restricted alphabet: a word with that zero letter cannot land in $J$. The nonzero idempotents of $J^0$ correspond to actual idempotents of $J$ (a product that survives the quotient is unchanged), and their fibres equal the original fibres. The Rees classification then gives (2) in each factor, with no letter extension used in the learning result. Alternatively the Rees graph proof uses only that all nonzero triples are reached, and works directly.

Conversely, in the structure of (1) and (2) each bad idempotent is the identity at a cycle vertex, and any positive word landing there must follow that cycle starting at that vertex. A fixed number of full turns first gives the identity of its vertex group, and its positive fibre consists exactly of the powers of that return word. Idempotents in $K$ are good. Thus F holds.

## Immediate obstructions and relevant subclasses

- Any strict chain of three regular $\mathcal J$-classes forces failure of F for all onto typings. The symmetric inverse monoid $\mathcal I_m$ for $m\ge2$ already has such a chain (empty map, singleton identity, and rank-two partial identity). The [general necessary direction](../fibre-necessity-2026-12-08/GENERAL_NECESSITY.md) then gives fixed-alphabet exponential lower bounds.
- A finite inverse semigroup is regular, and its minimal ideal is a group. Indeed its completely simple minimal ideal has commuting idempotents; in a completely simple semigroup, two idempotents in the same row or the same column generate, respectively, a right-zero or left-zero pair unless they agree. The Rees row and column sets must therefore each be singletons. Likewise a regular semigroup with zero has trivial group minimal ideal.
- For a finite Clifford semigroup, the structure in (1) reduces to a star of maximal groups above the minimal group. Condition (2) asks for one generating letter at each maximal group. A chain of three group levels is impossible under F.

**Sharp algebraic consequence when $K$ is a group.** A regular $S$ satisfying F must itself be inverse. Two different idempotents outside $K$ have both products in $K$, whether they lie at different vertices or in different factors. Each idempotent maps to $e_K$ under $\pi(x)=xe_K$, so both such products equal $e_K$. This last identity commutes with every element; all idempotents commute, and $S$ is regular. This does not say every inverse semigroup satisfies F. The product map $S\to(S/K)\times K$, $x\mapsto(x/K,\pi(x))$, is injective: the quotient separates all outside values, and the group map separates the values collapsed to zero.
