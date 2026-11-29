# 2026-11-29 — Primal data bound sharpened after Lean verification

Base: main commit 1805d6fc9e1461b95303bb518a8edd4b5484d1cc.
Branch: 09-primal-sharp-bound, merged into main by PR #187 (829a369).
English PDF rebuilt after the merge: 24 pages. Japanese PDF not yet rebuilt in the repository.

## Changes

- English main.tex: summary table (base line 316), cor:primal-data
  statement and proof (base lines 1012–1029).
- Japanese japanese/main_JP.tex: matching summary table (base line 217),
  statement and proof (base lines 730–744).
- Both now state the stronger polynomial inequality and its explicit
  consequence with denominator r+1 rather than 2r+1.
- Each base TeX source had exactly three matches for 2r+1; neither
  revised TeX source has a remaining match. The fixed-r,k exponential
  conclusion is unchanged. No other theorem, proof, or numerical claim
  in the TeX sources was altered.

## Mathematical check

KY2017 (Kanazawa and Yoshinaka, 2017, author manuscript, p. 7,
Algorithm 2 and the definition of Sub^<=m(D) immediately before it)
was consulted in project reader 04, pages 117–128. The original
algorithm retains E and H between resets and updates J every stage.
The tuple definition requires that all terminal blocks occur in order
in ONE datum, separated by arbitrary intervening words.
This agrees with the paper's learner definition and with TupleOccurs
in the Lean model; individual, independently chosen substrings are
not the candidate-tuple condition.

Put d = ||D_i|| = sum_{u in D_i} (|u|+1). For a rule at convergence,
with m <= r nonterminals, its terminal tuple (w_0,...,w_m) belongs to
Sub^{<=r+1}(D_t) at the last reset t <= i. For some u in D_t subset D_i,

    sum_j |w_j| <= |u| <= ||D_t|| - 1 <= d - 1,
    rho <= r + d - 1 <= d + r.

At convergence D_i is nonempty and M_n excludes epsilon, so d >= 2.
The existing bounds kappa <= d and |N| <= |Sub(D_i)|^k <= d^(2k)
are unchanged; a nonempty homogeneous kernel determines its type.
Theorem thm:deletion therefore gives

    3*2^n - n - 5 <= rho * |N| * max(kappa,1)
                  <= (d+r)*d^(2k+1)
                  <= (r+1)*d^(2k+2).

The last step uses d+r <= (r+1)*d since d >= 1. Taking the
(2k+2)-th root yields the explicit bound with denominator r+1.
The exponent and the fixed-parameter 2^{Omega(n)} conclusion are unchanged.

## Lean evidence and limits

Branch kuriyama-mathlib/bootstrap, commit 34c1e95:

- KuriyamaMathlib/KuriyamaMathlib/Learning/PrimalSharpBound.lean:
  KuriyamaMathlib.BracketedDoubling.primal_convergence_sharp_bound
  proves 3*2^n-n-5 <= (sampleSize (D i)+r)*(sampleSize (D i))^(2*k+1).
- Learning/PrimalCandidates.lean:
  tupleOccurs_total_length and primalStage_rhs_length.
- sampleSize is sum_{w in D} (w.length+1).

CI [run #191](https://github.com/growupkuriyama-hub/Papers/actions/runs/46249528804),
job 141304334531, completed successfully: independent primal candidate
audit, integrated audit, full library build, and textual guard.
The #print axioms logs were rechecked: primal_convergence_sharp_bound
and primalStage_rhs_length depend only on propext, Classical.choice,
Quot.sound; tupleOccurs_total_length depends on propext and Quot.sound.
No sorryAx or project axiom in these dependency lists.

The sharp theorem has the same hypotheses as the original verified
bound (n >= 2, k >= 1, observation preserves empty word and concatenation,
monotone exhaustive positive data in M_n, and PrimalStabilizes at i).
It applies to typed observations and to the constant Unit observation
for the untyped case. The model is relational/noncomputable, not an
executable implementation of KY2017 Algorithm 2 and not an independent
proof of unconditional convergence. The final explicit root bound via
d+r <= (r+1)d is a paper calculation, not claimed as a separate Lean theorem.
No Lean claim is added to the paper body.

## Pagination and build

The base English PDF is recorded as 24 pages. The edit is confined to
the corollary and table; no global layout changes were made.
The full revised PDF has not yet been rebuilt/verified at the time
of this record (GitHub source is accessible through the connector but
not through a local clone in this environment). Existing committed PDFs
are unchanged and must not be treated as the revised TeX output.
A full pdfLaTeX build and verification of the 24-page limit are required
before merging; the Japanese source should also be rebuilt with LuaLaTeX.
