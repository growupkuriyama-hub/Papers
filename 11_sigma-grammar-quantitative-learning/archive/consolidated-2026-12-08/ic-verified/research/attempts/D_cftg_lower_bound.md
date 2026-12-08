# Attempt: learning-level lower bound for the CFTG non-lifting (status: OPEN)

Goal: turn prop:cftg-exp (typed thickness 2^n) into a lower bound on characteristic samples / locking sequences.

Observations (2026-12-07):
1. Unary alphabet Gamma = {a/0, u/1, zeta/1}: monadic contexts = strings over {u, zeta}; sort-0 objects = strings . a.
   Sort-1 distributions = two-sided string distributions of factors (right part ends with a).
   With u -> id, zeta -> const: U_1 typing with exactly ONE letter of type 1 => by 02-v3 (isolated letter) the CFG data
   are polynomial. So the affine example of cor:nonlifting(i) probably does NOT give a learning lower bound.
2. Use two letters of type 1 (u1, u2 -> id): 02-v3 says this U_1 typing has exponential data for CFGs.
   Obstacles to transfer:
   (a) the identity context (size 0, type id) is a generated sort-1 object and is compared with type-1 factors;
       fix: refine the typing by a fresh type for the identity context (a homomorphism, since size 0 <=> identity);
       refinement is allowed (prop:lift-minimal only needs agreement on sort 0).
   (b) sort-0 objects add a suffix-substitutability condition (left distributions of suffixes . a) that 02-v3's targets
       need not satisfy.
   (c) contexts of Sigma^1_Gamma are function representations of all templates; for unary alphabets these are
       (prefix, suffix) pairs, so (b) and the factor condition seem to be all; to be checked.
Next: take #1 Prop 6.4 / 02-v3 lower-bound family, check (b).

## Barrier for re-using paper 10's targets in Sigma^1_Gamma (2026-12-07)
Paper 10's targets L(G_n) come from grammars with (D) distinct right-hand sides and (R) reset-freeness, so trees
determine states nu(t) and contexts determine required states X(C). For a 1-context s let q -> nu(s[t]) (t of state q)
be its state map; by (R) it is a partial injection. Two 1-contexts s, s' sharing one second-order context (C, t) agree
at the state nu(t) only; 1-context substitutability needs agreement on the whole domain. So membership of these targets
in C_{lift h} over Sigma^1_Gamma is not automatic; a lower bound needs targets whose 1-context state maps are determined
by one point (e.g. single-state domains), which the doubling gadgets do not give.
Filtering by sort-0 types (L cap h^{-1}(F)) DOES preserve lifted substitutability in any signature (contexts induce
type maps), so only membership of L itself is missing.
