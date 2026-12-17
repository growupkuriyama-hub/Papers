# Paper 11: proof verification

See [current statement coverage](COVERAGE_CURRENT.md) for the exact
manuscript revision, current numbering and scope of the checks.
This is a work in progress, not a certificate for the whole paper.
The [historical coverage](COVERAGE.md) retains earlier checkpoints.

On the current word-only edition, the highest-level positive CFG result is
`P11.FixedTyping.AlignedBlocks.polynomial_representatives_of_bad_fibres`.
It no longer takes a factorization-forest premise.
[Run-cover checkpoint](checkpoints/outside-run-cover-2026-12-11.md).
The [December 12 checkpoint](checkpoints/word-diagnostics-2026-12-12.md)
checks the transient-idempotent lemma, the two local-product consequences
of (F), and the algebraic and labelled-pair portions of the word diagnostics.
The complexity statements are not certified.
The [nullable and word-reconstruction checkpoint](checkpoints/nullable-word-2026-12-12.md)
transfers the representative bound to the four binary rule forms, and checks
soundness and coverage for the direct word-factor grammar.
Numbering in the older implementation notes below refers to those earlier drafts.

From this directory with Elan and the pinned Lean toolchain:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean FixedTypingSmoke.lean
lake env lean -DwarningAsError=true CFGOutsideRunSmoke.lean
lake env lean -DwarningAsError=true WordDiagnosticSmoke.lean
lake env lean -DwarningAsError=true NullableWordSmoke.lean
lake env lean Smoke.lean
lake env lean TreeSmoke.lean
lake env lean ReconstructSmoke.lean
lake env lean CutSmoke.lean
lake env lean MarkerSmoke.lean
lake env lean MarkerCoverageSmoke.lean
lake env lean SortedFactorsSmoke.lean
lake env lean RankedPluginSmoke.lean
lake env lean SourceInliningSmoke.lean
lake env lean FragmentCoverSmoke.lean
```

- `P11/Contexts.lean`: concrete generated objects and functions of linear
  one-hole terms over sorted, finite-arity operations; distribution congruence
  (Lemma 3.2) by changing a finite set of arguments one at a time.
- `P11/Grammar.lean` and `P11/Evidence.lean`: exact fibre filtering on
  finite grammars in the original signature, preservation of canonical
  substitutability, and the two distinct evidence exclusion conclusions
  of Lemma 3.7. The learner part is semantic locking and explicitly
  constructs a text of the nonempty filtered language using encodability.
  Typed refinement uses all typed pairs (including unproductive pairs);
  this yields the same language. It does not prove the productive/reachable
  pruning and quantitative counting needed elsewhere in the paper.
- `P11/Reconstruction.lean`: the actual equivalence quotient of available
  objects, finite rules and initial classes, soundness by distribution
  congruence and monotonicity by a map of quotient classes (Proposition 3.4).
- `P11/Witnesses.lean`, `P11/Reach.lean`, `P11/Characteristic.lean`,
  `P11/SampleSize.lean`, `P11/CharacteristicBound.lean`, and
  `P11/Pruning.lean`: Theorem 3.5, end to end from the original finite
  grammar. The proof builds the typed refinement, removes unproductive
  and unreachable states, selects minimum distributional representatives,
  constructs witnesses, and proves both bounds on the sample. Shortest
  paths have length at most the number of nonterminals minus one.
  The nullary arity case uses a separate bound on representative sizes.
  The finite decomposition coverage and additivity requirements are
  explicit input hypotheses, just as in the paper.
- `P11/TextLearner.lean`: Proposition 3.6’s prefix learner, syntactic
  convergence, and factor-two locking size given a correct Boolean
  membership interface. Complete covers provably preserve all observations.
  `P11/Saturation.lean` implements finite closure with a cardinality fuel
  and proves it sound and complete, including for cyclic rule systems.
  `P11/GrammarChart.lean` compiles chart rules from genuine typed applications
  and connects that closure to grammar derivations and the learner.
  This checkpoint uses explicit finite-chart data (executable cell equality,
  rule application enumeration and query-cover completeness); derivation
  of those data for the concrete tree signature and the time bound are open.
  The next modules supply more of this data:
  - `P11/CompileChart.lean` enumerates all covered rule applications
    and initial cells from a finite grammar and a downward-closed value cover.
    It uses executable dependent tuple enumeration, including the nullary tuple.
  - `P11/TreeChart.lean` constructs that cover directly from the query
    for single-sort ground tree operations placing each input at a subtree.
    This includes ordinary ranked tree grammars, without a bound on terminal arity.
  - `P11/FiniteQuotient.lean` decides equality in the reconstruction
    quotient by computing the reflexive, symmetric, transitive closure of
    its finite decidable edge relation.
  - `P11/CompileReconstruction.lean` constructs the quotient grammar and
    chart inputs from executable lists of candidate operands, contexts and
    operations and a downward-closed query cover, and connects them to
    Proposition 3.6 without an assumed membership oracle.
  - `Smoke.lean`, `TreeSmoke.lean`, and `ReconstructSmoke.lean` verify
    saturation, repeat updates, quotient reachability, concrete tree acceptance,
    and the compiled machine on a concrete nullary reconstruction.
  - The tuple counter bounds the number of pre-filter tuples by
    `q ^ m` at arity `m` when each input has at most `q` candidates.
  - `P11/TreeCuts.lean` enumerates rooted cuts with up to k pairwise
    incomparable addresses and distinct hole labels on ordered trees. It
    proves completeness for the specified address/mark description, that
    separated cuts succeed and preserve the chosen hole positions, an
    exact one-hole split/plug inverse, and a bound of `n*(n*k+1)^k` on
    the raw candidate count for n node occurrences. Membership in the
    list alone does not certify a well-typed template. A separate filter
    checks that exactly the labels 0 through j-1 occur, once each, for
    rank j; terminal arities are not checked by this filter.
  - `P11/TreeMarkers.lean` enumerates and counts ordered entry/exit
    marker allocations on the original node-occurrence edges, including
    the stem and multiple markers at a single address. For m marker
    occurrences on n edges the raw list has `m! * n^m` entries; m is at
    most `b*(k+1)` for b operands of rank at most k. Enumeration does not
    determine whether an allocation decodes to a valid operation.
  - `P11/MarkerDecoder.lean` proves an exact inverse between accepted
    annotated trees and the two-mode template/operand syntax.
    `P11/MarkerSemantics.lean` checks ranked terminals, prescribed operand
    profiles, and linear parameter/exit use; filling the extracted
    operand skeletons with the recorded payload values preserves the
    expanded result. `P11/MarkerOverlay.lean` connects this parser to the
    finite marker allocation enumeration without shifting addresses,
    and proves expansion equality and profile validity for every output.
    `P11/MarkerBounds.lean` enumerates all profiles at fixed bounds and
    proves a uniform polynomial on the number of returned decompositions.
  - `P11/MarkerCompleteness.lean` recovers a valid address record from
    any marked tree and proves that replay reconstructs it exactly.
    `P11/MarkerCoverage.lean` proves that every ranked, linear inlined
    template supplies an allocation of the required markers. As a result,
    the recovered list is exactly the valid inlined templates expanding
    to the queried tree, not merely sound for a supplied allocation.
    `P11/MarkerSearchBound.lean` combines ranked cuts and bounded-profile
    decompositions and proves a polynomial bound in the original query's
    expanded node count, with repetition included.
  - `P11/MarkerFactors.lean` detaches the marked representation into
    an ordinary outer expression and separately indexed operand shapes.
    `P11/SortedMarkerFactors.lean` constructs a dependent tuple at the
    input profile and proves expansion agreement under independent
    evaluation. `P11/RankedGrammarBridge.lean` connects encoded
    applications of a semantically presented operation to actual
    `TypedOp` and `Grammar.Derives` at bounded parameter sorts.
    `P11/RankedRuleSearch.lean` filters the marker search for a known
    operation and its exact input tuple; it compares ordinary detached
    syntax, not the expanded result alone. `P11/RankedPlug.lean`
    implements rank-one plugging as a total operation on the ranked
    carriers. The smoke suite runs a two-sort grammar application all
    the way from marker search to its kernel-checked derivation.
  - `P11/SourceCompiler.lean` now builds the encoding from an ordinary
    independently well-formed outer template and ranked input trees.
    `P11/SourceNormalization.lean` proves that argument maps agree
    after placing each argument at its numeric slot; ordered terminal
    children are not reordered. `P11/SourceRuleBridge.lean` proves
    existence of a computed and recovered code for a presented typed
    operation and ordinary well-formed source data.
  - `P11/TreePrune.lean` proves fragment transitivity and that each
    operand of a well-formed application is a fragment of its result.
    `P11/GrammarFragmentCover.lean` turns this into a downward-closed,
    executable cover and an exact membership chart under ordinary
    source-readiness conditions on the grammar rules.
    `P11/PruneAddressSound.lean` proves every address-enumerated
    candidate is a genuine fragment.
  - `P11/PruneAddressReplay.lean` replays a structural pruning from
    numbered address marks; `P11/PruneAddressComplete.lean` proves that
    every ranked fragment is returned by the bounded address search.
    `P11/GrammarAddressCover.lean` uses that search in the exact chart.
    `P11/AddressChartBudget.lean` proves polynomial cell, application
    and saturation-round counts at fixed parameter/rule arity bounds.
    The direct, potentially exponential cover is only an auxiliary
    implementation. Primitive operation costs and the reconstruction
    and prefix-wide end-to-end time bound remain open.
- `COVERAGE.md`: manuscript-level accounting. A checked lemma is not credited
  to later statements merely because they use it. Native-code
  substitutability for unbounded levels is not yet formalized.

The prepend construction follows the one in Paper 10, generalized here
to semantic locking and arbitrary proper sublanguages. No proof holes
or custom axioms are introduced.

## Current manuscript checkpoint

- `P11/TextLearner.lean` proves the exact cost of repeating a chosen
  sample member and then chooses a cheapest member. The compiled-cover
  theorem also proves nonemptiness of the sample from nonemptiness of
  the target (the empty reconstruction has no initial classes).
- `P11/RankZeroDAG.lean` proves that each rank-zero template adds at
  most its terminal cost to the inventory of distinct ground subtrees.
  A program of at most `2*n` lines with cost at most `C` per line
  accordingly yields observations of DAG size at most `2*C*n`.
  This is the counting part of Proposition 6.2, not the full result.
  Check the small duplicated-subtree example with
  `lake env lean RankZeroDAGSmoke.lean`.
- `P11/RankZeroGrammar.lean` constructs the program: select an enabled
  rule with an unselected left-hand side at each stage, extend along
  shortest reaching traces, and use the resulting observations in the
  reconstruction. The check starts with the original grammar and uses
  its actual productive, reachable typed refinement. On the rank-zero
  graft and cover interfaces it checks both the characteristic-sample
  and locking-sequence bounds of Proposition 6.2, in terms of the exact
  cardinalities of that refinement.
- `P11/LiftCardinality.lean` proves both size estimates used by
  Proposition 6.2: at most `|N| * |A|` ready nonterminals, and at most
  `|R| * |A|^b` ready rules. The rule estimate first counts type tuples
  for each input rule, then proves that each pruning step cannot increase
  the number of rules.
- Next: extend the productivity/trace line-count argument to many-sorted
  programs for Proposition 6.3. Unlike Proposition 6.2, that result
  counts template instructions rather than distinct ground subtrees.

## Current fixed-typing manuscript

- `P11/FibreWords.lean` models positive-word semigroup typings, proves the
  free-word common-power criterion, and proves the comparable-idempotent
  step in Theorem 7.1. It does not prove the whole classification.
  The new statements are included in `Audit.lean`.

- `P11/RectangularIdeal.lean` constructs the unique homomorphism extending
  the rectangular-group coordinate.
- `P11/NilpotentPrefix.lean` proves the finite prefix collision bound
  after the zero quotient has been formed.
- `P11/GroupPrefixSplice.lean` proves the group-prefix interval replacement
  step for §7.2 without assuming commutativity. The transducer/grammar
  bridge is outside this checkpoint.

## All-finite-semigroup algebraic checkpoint

See [current coverage](COVERAGE_CURRENT.md#algebraic-reduction-for-the-current-all-finite-semigroup-theorem).
`LocalCorner`, `MinimalCorner`, `GuardedBlocks`, and `GuardedCriterion`
verify the raw guarded-factor threshold used in §7. `SentinelProduct`
verifies the neutral interval in the actual local group of a minimal
ideal. `WitnessedPeriods` checks the canonical-word identities and exact
period test. These checks do not require a rectangular ideal. The
representative length theorem is not yet verified.

## Binary CFG sentinel checkpoint

`BinaryCFG`, `CFGSentinelPlan` and `CFGMarkCompile` record the exact
derivation, nonoverlapping marked occurrences and independent gap
shortenings. `CFGSentinelCode` combines those results with the local
group and word-distribution checks. `CFGPureHeight`, `CFGSeedDensity`,
`CFGMinimalSeeds` and `CFGBaseSeeds` verify the shortest-parse height,
minimal-mark counts and the first layer of seed alternatives.
Run `lake env lean CFGSentinelSmoke.lean` to replay two different
interior replacements, adjacent seeds, and minimal mark selection.
See [statement coverage](COVERAGE_CURRENT.md#positive-binary-cfg-checkpoint)
for the precise limits of this checkpoint.

## Shared sentinel construction and pairs

`CFGSeedConstruction` builds the guarded macro alternative and then
an idempotent super-seed alternative; `CFGDenseSentinels` obtains a
dense set of positions with one common literal. `CFGSharedPeriods`
extracts two such positions and verifies the corresponding witnessed
distribution identities. The result is local: the occupied-scale
and interchange bound are still open in the formalization.

```sh
lake env lean -DwarningAsError=true CFGSharedSeedsSmoke.lean
```

## Spacing, canonical window and occupied grid

`CFGSentinelPeriodData` computes actual start distances in the
original derivation. `CFGCanonicalWindow` builds the shifted
accepting context and exact period test. `CFGGridSelection` checks
the occupied-grid estimates and returns actual retained marks;
`SentinelCodeProduct` checks acceptance of permutations after
normalizing their total value. This does not construct the filler
or prove the final representative-length bound.

```sh
lake env lean -DwarningAsError=true CFGSentinelPeriodSmoke.lean
```

## Short scale codes, greedy filler and interchange groundwork

`CFGScaleCodes` constructs a literal code with a certified
value band at each good scale. `SentinelScaleSchedule` and
`CFGScaleFiller` construct one fixed filler with an exact total
value. `CFGInterchangeCut` locates a balanced subtree of a real
parse; `InterchangeRecordCount` supplies the conditional
counting argument. The literal boundary-record construction is
still open.

```sh
lake env lean -DwarningAsError=true CFGScaleCodeSmoke.lean
```

## Many sentinels (complete on the positive binary CFG interface)

The literal splice, balanced complete-code count and grammar exchange
feed the exponential versus polynomial record bound. The retained
scales and greedy filler are constructed, not assumed. The last
arithmetic reduction obtains the polynomial representative cost,
and shortest reaching contexts put it on the manuscript's `N,T`
interface. `CFGManySentinels` checks Lemma 7.2 and
`CFGIsolatedRepresentative` checks Corollary 7.3. The expressiveness
and whole fixed-typing sufficiency theorem are not certified by these
results. See `CFGInterchangeSmoke.lean` for internal and exterior cuts,
plus a regression in which two distinct indices have the same spelling.


## Aligned block slices

The positive product grammar preserves the exact nonempty cell
languages, including when an internal raw child emits no tokens.
For fixed width it has linear label and rule growth and ordinary
thickness polynomial in the number of raw nonterminals and their
ordinary shortest-yield bound. The proof also covers literal suffix
deletion at a noninitial raw label. See the [verification checkpoint](checkpoints/block-slices-2026-12-09.md).


## Outside-type representatives

Short pure literals preserve language, realized types and pure-yield
availability at old labels. For a given bounded factorization prefix,
the aligned slice yields a short distribution representative of every
outside type at a reachable label. The [marked-slice proof](checkpoints/marked-slice-access-2026-12-10.md)
transports the same uniform bound to original positive binary CFG
occurrences. [Proposition 7.4](checkpoints/minimum-anchors-2026-12-10.md)
now lifts the bound to all realized types using an intrinsic minimum-ideal
argument. To run the nonabelian regression from a fresh cache:

```sh
lake build +Mathlib.GroupTheory.Perm.Basic +Mathlib.Data.Fintype.Perm
lake env lean -DwarningAsError=true CFGMinimumAnchorSmoke.lean
```

The run-cover checkpoint discharges the forest input by an independent
argument, using only the conclusion needed for this proof. Nullable
normalization and the full evidence theorem remain separate.
