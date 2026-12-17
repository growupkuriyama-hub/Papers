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
| P10 | LG semigroups: finite cancellation number on positive types, rows/fan-out f (prop:lg-kappa) | CHECKED-LOCAL + CHECKED-FINITE (f=1, Rees matrix semigroups over Z3, S3; lg_window_check.py) | NEW proof (sparse windows/clusters on Rees coordinates); f>=2 nonabelian uses 02-v4 block lemma; cluster fix 2026-12-07 for merging templates |
| T4 | CFG, S in LG => tau <= T+(kappa_1-1)mu(C+(r-1)T), T=m(C+r theta) (eps allowed) / C+r theta (eps-free) (thm:cfg) | CHECKED-LOCAL | linear in m theta for eps-free: matches 02-v3 rep size up to constants |
| P5 | S not in LG => kappa = inf (prop:cfg-kappa) | CHECKED-LOCAL | does NOT give a data lower bound (02-v3 isolated letters) |
| T5 | eps-free f-MCFG, S in LG => tau linear in mu theta (thm:mcfg) | CHECKED-LOCAL | same shape as 02-v4 Thm A reps; nonabelian f>=2 depends on 02-v4 block lemma |
| P6 | empty components: trivial fresh-identity typing, fan-out 2, tau >= 2^n (prop:empty) | CHECKED-LOCAL + CHECKED-FINITE (n<=8, E2) | |
| P7 | lift minimality (prop:lift-minimal) | CHECKED-LOCAL | |
| T6 | all basic translations bijective => kappa(lift) <= A_k(b_k+k+1) (thm:cftg-poly, lem:power, lem:pattern) | CHECKED-LOCAL + CHECKED-FINITE (chain case, Z3, 60 random nested patterns with rows; cftg_chain_check.py) | NEW (generalised 2026-12-07 from automorphic linear group observers); Mirsky chain/antichain; chain: conjugation identity in Sym(A)^rows; antichain: cancellative bound in power algebra A^rows |
| T7 | dichotomy for observers with a bijective basic translation (thm:dichotomy) | CHECKED-LOCAL | NEW |
| P8 | M_h^+ not in LG => exponential tau for monadic simple CFTG (prop:cftg-exp) | CHECKED-LOCAL + CHECKED-FINITE (n<=8, E1) | NEW; typed thickness only |
| C2 | affine observer with constant op: poly on RTG, exp on monadic CFTG; semigroup observers with a bijective translation lift polynomially iff group; right-zero example (cor:nonlifting) | CHECKED-LOCAL | NEW |
| E2 | copying breaks shortening with automorphic Z3 typing (ex:copy) | CHECKED-LOCAL | |
| P9 | deletion: shortening survives on essential part (prop:deletion) | CHECKED-LOCAL | learning side not claimed |
| Q1 | observers with NO bijective basic translation: P(h) and M_h^+ in LG => P(lift)? (q:cftg) | OPEN | necessity proved; case with a bijective translation settled by T7 |
| Q2 | structural condition for lower-bound transfer | OPEN | |


## Round 2

| ID | New claim | Status | Boundary |
|---|---|---|---|
| A1 | Exact unary transfer with identity context | CHECKED-LOCAL | Prior string parser; no refinement |
| A2 | Binary guarded-comb positive data and ordinary DAG lower bound | CHECKED-LOCAL / CHECKED-FINITE | One fixed observer; whole RTG upper, canonical monadic lower; no SLP/time/count claim |
| B1 | Decide restricted cancellation via pattern automata | CHECKED-LOCAL | Full signature; not necessity for polynomial thickness |
| B2 | Simultaneous LG chain cancellation, all unary thickness | CHECKED-LOCAL | Any fixed context parameter bound, unary implies only 0/1 inhabited |
| B3 | Common-kernel, common-image, rank-one ideal criteria | CHECKED-LOCAL | All fixed parameter ranks |
| B4 | ≤3-state thickness dichotomy | CHECKED-LOCAL / CHECKED-FINITE | Arbitrary alphabet theoretically; finite check only one binary op and all constants |
| B5 | Projected minimal-ideal image criterion, full rank ≤2 case | CHECKED-LOCAL | Simultaneous rows, full blocks, exterior exact recovery |
| B6 | ≤5-state canonical-lift thickness dichotomy | CHECKED-LOCAL | Rank three uses two-image criterion; not data complexity |
| B7 | Six-state rank-four half-overlap obstruction to fixed section images, layered upper bound for example | CHECKED-LOCAL / CHECKED-FINITE | B7_SIX_STATE_OVERLAP.md; no general six-state conclusion |
| C1 | Polynomial-size signature-native straight-line characteristic sample | CHECKED-LOCAL | Existence for every target; no additivity or efficient compressed evaluation needed |
| D1 | Self-contained finite-Ramsey block replacement proof | CHECKED-LOCAL / CHECKED-FINITE | Gives an existence bound; 02-v4 sharper quantitative bound not re-claimed |

## Round 3

See research/round3/LEDGER.md for the full lift classification, pair graph, minimal observer, corrected identity case and compressed output obstruction.
