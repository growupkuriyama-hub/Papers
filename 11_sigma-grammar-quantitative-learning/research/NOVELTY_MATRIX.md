# NOVELTY MATRIX (honest)

| result | relation to known work | novelty |
|---|---|---|
| thm:shorten, thm:congruence, prop:abelian, prop:cancellative | many-sorted transcription of paper 10 Sec 3.3 | LOW (careful hypotheses: additivity, costs 0 via lexicographic minimality, typing on objects) |
| prop:rowgroup | (i)(ii) easy; (iii) = 02-v4 block lemma | LOW |
| thm:charsample | count = Yoshinaka Lemma 3; total size bound analogous to paper 10 thm:charsample; tau_rep refinement | LOW-MEDIUM |
| ex:detour | simple observation | LOW (useful conceptually) |
| thm:cfg (+lem:emptiness) | polynomiality known (02-v3) with better degree | LOW; new only in allowing eps/unit rules in the same argument |
| thm:mcfg | 02-v4 Thm A with worse degree, allows permuting/merging | LOW |
| prop:empty | new small counterexample, explains eps-free convention | MEDIUM-LOW |
| prop:lift-minimal | easy but new framing | MEDIUM |
| thm:cftg-poly, thm:dichotomy | NEW: lift of observers with bijective basic translations (incl. automorphic linear group observers, quasigroups) to simple CFTG of any parameter rank; chain/antichain argument on nested holes; dichotomy when some translation is bijective | MEDIUM-HIGH (main new theorems) |
| prop:cftg-exp, cor:nonlifting | NEW: P on RTGs does not lift; translation semigroup criterion | MEDIUM |
| prop:deletion, ex:copy | small | LOW |

Assessment: without the CFTG section the paper would be a re-statement (NO-GO as an independent paper).
With it, a modest independent contribution; still needs either Q1 or a learning-level lower bound to be strong.


## Round 2

- Yoshinaka 2015: cardinality and qualitative typed/substitutability framework are not new; the mass estimate uses minimal distribution representatives.
- Paper 02-v3 / TCS #1: bracketed finite word family and factor parser motif are inherited. New: same fixed branching observer separates RTG (for its full typed class) and monadic simple CFTG by a required positive tree. Separate spine/side-hole proof is essential; unary transfer alone gives a thinner originality claim.
- Paper 10: RTG algebraic shortening and exclusion templates are prior. New: canonical higher-sort maps, simultaneous-row LG cancellation, small-carrier lift classification, effective restricted cancellation. Finite section needs no Paper 10 classifier.
- 02-v4: noncommutative multiple-row block replacement still an explicit dependency; do not claim a new standalone bound in that scope.

- Minimal-ideal projected-image argument: local-group conclusion for all unary observers and all ≤5-state observers of arbitrary ranked alphabets; independent of finite RTG table classifications. Numerical tests do not prove this theorem.

- Signature-native straight-line programs yield polynomial characteristic descriptions; ordinary tree SLP representations themselves are established (Lohrey–Maneth–Schmidt-Schauß 2012). Contribution is the quantitative characteristic-evidence contrast, not the compression formalism.
- The prior noncommutative block-replacement result is still credited to 02-v4; Appendix A now contains an independent existence proof using finite Ramsey and does not need the sharper unpublished bound.
