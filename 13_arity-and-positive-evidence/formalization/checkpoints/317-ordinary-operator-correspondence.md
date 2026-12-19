# CP317 — Ordinary tuple operator correspondence in both directions

Current manuscript pin checked: `c5db9b18098cc6caaa32599c1fb77406df989eb5` (#854).
Compared to #852, all statement environments are unchanged in both
languages; the prose relocates the rectangle property to its use in
§3. The targeted smoke proves the rectangle equivalence, not just
one implication, and checks the existing `subTwo_refine` used for
the joint typing. Roster still 40 numbered entries + 2 unnumbered
definitions in each language.

The unnumbered §7 definition of the **ordinary tuple operator** is
now connected to the actual native grammar, without a promise on
the finite input data:

1. Native named trees decode inductively to the printed derivations.
   Each tested native node supplies two observed displays of equal
   type, via `names_exact`. It decodes to an exact decomposition if
   the displays agree; otherwise it emits a strict link then an exact
   decomposition. Repeated links do not require transitive adjacency.
2. The fresh-start links decode to the printed start rules at raw
   positive data. The additional native raw-literal rules do not
   enlarge the language: a rank-zero unit-output decomposition at
   that same observed datum replays them.
3. `ordinary_printed_positive_iff` and `ordinary_printed_accepts_iff`
   establish fixed-cap equivalence, including the independent epsilon
   bit. `ordinary_printed_uncapped_iff` uses the greatest observed
   length as the finite rank ceiling. Each child's positive component
   occupies a disjoint part of its displayed output, so its role is
   accounted for in `candidate_budget`. The proof includes the case
   of data with no positive word, for which there is no printed
   positive start and only the explicit epsilon branch can succeed.

Lean 4.19.0 compiled the two native modules and targeted smoke files
with warnings as errors. Eight native checks and five tuple-context
checks report only standard axioms and no `sorryAx`. The revised
bilingual roster check passed. This is not a full-package audit.
Neither TeX nor PDFs were modified.

**Next.** Carry this equality through the actual enlargement of data
in Proposition 7.7; match the operator's use in the explicit
quantifiers of Theorem 2.6 (including its empty-target convention
and the arbitrary comparison class in the forcing clause).
Then finish statement/definition reconciliation for the fixed
editorial edition, full package build, all smoke regressions and
complete axiom audit.
