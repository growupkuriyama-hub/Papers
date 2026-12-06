# LEDGER

Status vocabulary: DRAFT / CHECKED-LOCAL (re-read by the same Claude session) /
CHECKED-FINITE (finite computation) / REFUTED / OPEN. No item has an independent audit.

| id | claim (main.tex label) | status | notes |
|----|------------------------|--------|-------|
| L1 | additive size => size = sum of costs (lem:additive) | CHECKED-LOCAL | trivial |
| T1 | shortening bound tau <= T+(kappa-1)mu(C+(r-1)T) (thm:shorten) | CHECKED-LOCAL | lexicographic (size,nodes) minimality handles c_f=0; = paper 10 cancellation criterion when C=1 |
| T2 | congruence criterion with T=max(T_alpha,C) (thm:congruence) | CHECKED-LOCAL | |
| C1 | layered chain closed form (1+kappa mu r)^l (theta+2C) (cor:layered) | CHECKED-LOCAL | arithmetic re-done once |
| P1 | seq. abelian layer kappa <= max class size (prop:abelian) | CHECKED-LOCAL | as paper 10, many-sorted |
| P2 | cancellative layer kappa <= 1+r^(s-2) (prop:cancellative) | CHECKED-LOCAL | as paper 10, s = max class size over sorts |
| P3 | row-group layer (prop:rowgroup) (i) abelian D(G^w) (ii) w=1 |G| (iii) general via 02-v4 block lemma | (i)(ii) CHECKED-LOCAL; (iii) DEPENDS on 02-v4 lemma:block-replacement (not re-verified here) |
| L2 | distribution congruence (lem:distcong) | CHECKED-LOCAL | contexts = function representations (fixed 2026-12-07: term-contexts made CON(d) infinite) |
| P4 | soundness/monotonicity of typed operator (prop:sound) | CHECKED-LOCAL | qualitative part is Yoshinaka 2015 Lemma 2 on Sigma^h |
| T3 | characteristic sample total size <= (n_h+|R^h|) n_h (C+r tau_rep) (thm:charsample) | CHECKED-LOCAL | count part = Yoshinaka Lemma 3 (known); reps may be distributional |
| E1 | detour example: tau exponential, tau_rep = 1 (ex:detour) | CHECKED-LOCAL | |
| L3 | emptiness lemma CFG tau(G,eta) <= m(C+r theta) (lem:emptiness) | CHECKED-LOCAL | |
| T4 | CFG, S in LG => poly tau incl. eps and unit rules (thm:cfg) | CHECKED-LOCAL | relies on paper 10 chain (thm:semigroups (4)=>(2)) |
| P5 | S not in LG => kappa = inf (prop:cfg-kappa) | CHECKED-LOCAL | does NOT give a data lower bound (02-v3 isolated letters) |
| T5 | eps-free f-MCFG, S in LG => poly tau (thm:mcfg) | CHECKED-LOCAL | nonabelian case depends on 02-v4 block lemma; recovery of 02-v4 Thm A polynomiality only |
| P6 | empty components: trivial fresh-identity typing, fan-out 2, tau >= 2^n (prop:empty) | CHECKED-LOCAL + CHECKED-FINITE (n<=8, E2) | |
| P7 | lift minimality (prop:lift-minimal) | CHECKED-LOCAL | |
| T6 | automorphic linear group observer => kappa(lift) <= A_k(B_k+k) (thm:cftg-poly) | CHECKED-LOCAL (re-read twice) | NEW; Mirsky chain/antichain + conjugation identity in G^(rows) and Sym(G)^(rows) |
| P8 | M_h^+ not in LG => exponential tau for monadic simple CFTG (prop:cftg-exp) | CHECKED-LOCAL + CHECKED-FINITE (n<=8, E1) | NEW; typed thickness only |
| C2 | affine observer with constant op: poly on RTG, exp on monadic CFTG (cor:nonlifting) | CHECKED-LOCAL | NEW |
| E2 | copying breaks shortening with automorphic Z3 typing (ex:copy) | CHECKED-LOCAL | |
| P9 | deletion: shortening survives on essential part (prop:deletion) | CHECKED-LOCAL | learning side not claimed |
| Q1 | monadic CFTG: P(lift) iff P(h) and M_h^+ in LG ? (q:cftg) | OPEN | necessity proved |
| Q2 | structural condition for lower-bound transfer | OPEN | |
