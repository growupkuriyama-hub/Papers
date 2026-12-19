# CP316 — Native replay in one direction; restated Lemma 2.1

Latest source pin checked in this checkpoint:
`437b9d6f17c7fa6fec6de4f49fc6f136d92e859e` (#852).
Relative to the initial pin #847, only the two classification TeX
files changed in the active bilingual manuscript. The roster check
confirms that the only changed statement body is `lem:onecontext`.
Numbering and the 40 + 2 inventory have not changed.

**Lemma 2.1.** The new positive statement about a pair at an explicit
type is checked by `dec19_pair_at_type`; the old pairwise-set conclusion
is checked by `one_context_one_class`. The wrapper
`dec19_length_at_type` uses only the absence of equivalence for
different lengths **at the specified type**. The three corresponding
axiom queries passed in `Dec19TypedContextSmoke.lean`.

**Printed ordinary operator to actual native hypothesis.**
`replay_ordinary_display` uses the actual finite row and name
enumerations and the actual grammar replay theorem.
`replay_observed_link` supplies a good, rank-one identity at each
fan-out, verified on the native output tree. `printed_replay_native`
then inducts on actual typed derivations of explicit links and exact
decompositions; `printed_positive_sentence_replay` adds the fresh
start for each positive datum. The theorem is for arbitrary finite
data and rank cap at least one, not just data within a comparison
language. No link composition is postulated. Permitting self-links in
the replay relation only enlarges the direction proved here; the reverse
should use the printed strict-link convention or eliminate self-links.

Built the dependencies `P13.NativeRuleReplay P13.CappedUnaryAdapter`
and checked the new file and `Dec19NativeOrdinaryLinksSmoke.lean` with
warnings as errors on Lean 4.19.0. All four named axiom checks list
only the standard axioms; neither audit has `sorryAx`. Current roster
regression also passed. This is not a full-package pass.

**Next.** Extract a tested-rule witness from each native non-start
derivation node, factor it as a strict link (or no link if the names
are equal) and a displayed decomposition, and induct through the
dependent child indices. Show the extra raw-data start rules add
nothing (the rank-zero literal decomposition already suffices).
Reconcile the epsilon bit and uncapped rank ceiling; then use the
result to check the top-level evidence quantifiers. Preserve the
verified CP314–315 two-hole correspondence and run the fresh full
audit before declaring the fixed edition complete. No TeX or PDFs
were changed by this checkpoint.
