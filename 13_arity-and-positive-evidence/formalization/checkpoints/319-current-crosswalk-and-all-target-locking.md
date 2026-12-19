# CP319 — Current edition crosswalk and all-target locking

Pin: `c5db9b18098cc6caaa32599c1fb77406df989eb5`. Continues CP318.
The [current crosswalk](../COVERAGE_DEC19.md) lists every active
numbered item in order and separately covers the two new unnumbered
definitions. The roster test now checks the crosswalk against
both active include trees. Removed claims are not counted.

The new `dec19_locking_all_quantifiers` theorem proves the exact
all-target version with one learner and one polynomial. On a
nonempty target it uses the bound from the cheapest repeated example.
On the empty target it gives an actual empty lock for the same
learner. The necessity uses the already-checked nonempty hard
families, so permitting an empty target cannot weaken it. Its
named axiom check, together with the other four quantifier queries,
reports only the standard axioms. The crosswalk roster check passes.

Proof correspondence notes: the crossing-components example uses
the same language and native crossing grammar with an independent
checked non-CFG proof; the stricter annotation language in the
witness-cost proposition names exactly the successful occurrences.
The one-hole cut proof keeps the same rounding grouping and
short-change floor after the explanatory expansion; the final
completion proof needs only polynomiality, not the removed numerical
degree claim.

The fresh total smoke run and full named audit must still be
recorded before a final verification claim. Resume with the clean
aggregate build from CP318 or rebuild from the main pin, run all
`*Smoke.lean` and `Audit.lean` with warnings as errors, and check
for `sorryAx`. Recheck the active TeX against this pin before
closing or turn off the automation only after a verified finish.
