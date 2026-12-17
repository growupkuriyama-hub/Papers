# Statement coverage

**6/25 proof-bearing numbered results checked** in the consolidated
TCS main manuscript; Proposition 4.2 is partial. Count includes numbered
theorems, lemmas, propositions and corollaries, excluding definitions,
examples, remarks and the unnumbered summary theorem. The complete
proofs of Theorems 8.1 and 8.2 are now part of the manuscript; their
appendices do not duplicate the theorem count, but the
newly included numbered leaf-inflation lemma adds one. Proposition 3.6 has the stated computable-cover
hypothesis. The historical 6/27 and 6/24 denominators belong to earlier
manuscripts; no formal proofs were added by the editorial change.

| Number | Manuscript label | Status |
|---|---|---|
| Main theorem | unnumbered | NOT CHECKED |
| Definition 2.1 | def:cancellation | NOT CHECKED |
| Theorem 2.2 | thm:shorten | NOT CHECKED |
| Definition 3.1 | def:subst | MODEL ONLY |
| Lemma 3.2 | lem:distcong | CHECKED — `P11.distribution_congruence` |
| Definition 3.3 | def:operator | MODELLED — `P11.Candidates.reconstruct` |
| Proposition 3.4 | prop:sound | CHECKED — `P11.reconstruction_sound_mono` |
| Theorem 3.5 | thm:charsample | CHECKED — `P11.Grammar.characteristic_bound_original` |
| Proposition 3.6 | prop:text-learner | CHECKED FROM EXECUTABLE COVERS — `P11.CoverFamily.ExecutableCovers.textLearner` |
| Lemma 3.7 | lem:output-fibre | CHECKED — `P11.output_fibre_exclusion` |
| Proposition 4.1 | prop:lift-minimal | CHECKED — `terminal_lift_factor`, `terminal_lift_thickness` |
| Proposition 4.2 | prop:poly-updates | PARTIAL — exact chart and bounded sample enumeration; see checkpoints below |
| Lemma 4.3 | lem:pattern | NOT CHECKED |
| Proposition 4.4 | prop:pair-graph | NOT CHECKED |
| Lemma 4.5 | lem:long-products | NOT CHECKED |
| Lemma 4.6 | lem:lift-path | NOT CHECKED |
| Theorem 4.7 | thm:dichotomy | NOT CHECKED |
| Lemma 5.1 | lem:word-factors | NOT CHECKED |
| Theorem 5.2 | thm:semigroup-extension | NOT CHECKED |
| Corollary 5.3 | cor:robust-evidence | NOT CHECKED |
| Corollary 6.1 | cor:rtg-affine | NOT CHECKED |
| Lemma 7.1 | lem:physical-parser | NOT CHECKED |
| Definition 7.2 | def:cuts | NOT CHECKED |
| Lemma 7.3 | lem:binary-coding | NOT CHECKED |
| Theorem 7.4 | thm:negated-projection | NOT CHECKED |
| Theorem 7.5 | thm:minimal-boundary | NOT CHECKED |
| Remark 7.6 | rem:sort-two | NOT CHECKED |
| Theorem 8.1 | thm:cyclic-upper | NOT CHECKED |
| Theorem 8.2 | thm:affine-lower | NOT CHECKED |
| Corollary 8.3 | cor:rtg-monadic | NOT CHECKED |
| Lemma B.1 | lem:inflation | NOT CHECKED |

The Proposition 3.6 checkpoint matches the TCS text at main `2346dacee03d51e5aa6a286caf0c1a7708fbf16b`.
It proves the learner, exact grammatical membership via finite saturation, syntactic convergence, and the weighted locking bound with executable finite charts supplied uniformly. Chart generation, including decidable equality for the finite reconstruction quotient, is kept as an explicit interface, not a membership oracle. No polynomial-time bound is credited.
The compiler now constructs the finite charts given finite grammar lists and a
downward-closed cover, not an enumeration of covered rule applications.
For ground ordered trees the cover itself is computed from the query.
Equality of observer types and finite listed contexts decide elementary edges;
saturation decides equality of the actual quotient nonterminals. The reconstructed
rules, initial classes and charts are then compiled from the executable covers.
The candidate tuple bound `q ^ m` is checked, but no polynomial time claim is made.
Next: implement and prove the concrete cut/plug cover for context-valued objects
and account for the full running time (current Proposition 4.2).
The auxiliary cardinal estimate on all possible lifts before pruning, and the effective
enumeration statements for concrete signatures, are not claimed here. Native-code
substitutability at unbounded levels still requires an exact tree/address model.

## Proposition 4.2 partial checkpoint (TCS main after PR #252)

`P11/TreeCuts.lean` verifies the rooted address/mark candidate enumeration,
its `n*(n*k+1)^k` count bound, and the one-hole split/plug inverse
(including the identity context). Multi-hole antichain cuts are proved
to succeed and place all prescribed distinct parameters. A checked filter
retains precisely contexts with each of the required rank labels once. `P11/TreeMarkers.lean` also verifies exhaustive ordered marker allocations,
including stem and coincident cuts, with exact raw count `m! * n^m` and
`m ≤ b*(k+1)`. The remaining bridge is to decode precisely the valid
allocations as typed template applications and prove full update time.
**Proposition 4.2 remains partial.**


### Marker decoder checkpoint

For a supplied bounded allocation, the two-mode parser recovers the outer
template and operand bodies, with an exact round trip to accepted marked
syntax. Terminal arities, the stated profile, and once-only parameter/slot
use are reflected in propositions. Overlay/erasure preserve the expanded
target; the returned list has the pre-existing factorial-times-power
count as an upper bound. This characterizes and verifies *decoded
allocations*. It does not yet prove that every concrete derivation
application yields such an allocation, nor polynomial update time.

For fixed operand and parameter bounds b and k, `P11/MarkerBounds.lean`
proves completeness of the enumeration of profiles and the uniform
candidate-output bound `(k+2)^b * (b*(k+1))! * n^(b*(k+1))`. This is a
list-size bound (including duplicates), not a complete accounting of
the run time of the concrete learner in Proposition 4.2.


### Exact marker coverage for inlined templates

`P11/MarkerCompleteness.lean` records marker addresses from arbitrary
annotated syntax and proves exact overlay replay, including shared-edge
stacks and identical subtrees at different addresses. In
`P11/MarkerCoverage.lean`, the recorded marker list for a valid template
is a permutation of the profile's prescribed markers.
`recoveredAtBounds_exact` now gives soundness and completeness for this
inlined syntax. The correspondence with full many-sorted grammar-level
application enumeration and the time bound for all of Proposition 4.2
remain separate obligations.

`P11/MarkerSearchBound.lean` composes the checked cut and exact template
enumerations. Cutting cannot increase expanded node count. For source
size N, the combined candidate list has length at most
`N*(N*k+1)^k * (k+2)^b * (b*(k+1))! * N^(b*(k+1))`.
This counts list entries, not the cost of comparing values, constructing
equivalence classes, or processing whole text prefixes.


### Detached, many-sorted application checkpoint

The decoder yields a detached outer expression and a dependent input
tuple, indexed by the intended profile rather than traversal order.
Evaluation of that detached expression with the typed operands gives
the same expanded result, of the stated output sort. The bridge theorem
for an existing `TypedOp` with a detached presentation certifies both
marker recovery and the corresponding one-step `Grammar.Derives`
conclusion when its immediate children are derivable. It requires an
encoding certificate for the concrete source application; it does not
assume that every such certificate is generated by the yet-unformalized
general source-template compiler. Proposition 4.2 remains partial.


The search can be restricted to an existing TypedOp presentation and
exact input tuple; searchApplication_spec characterizes its returned
entries without confusing distinct decompositions of the same tree.
Rank-one plugging into a ground tree is total on the ranked carriers,
and a concrete two-sort grammar exercises the complete connection.


### Constructing the marker code from ordinary source syntax

`P11/SourceCompiler.lean` proves that an independently well-formed
detached source template and supplied ranked operand trees produce a
valid inlined template. Source readiness states only terminal arities,
contiguous uniquely keyed call arguments, and operand ranks/alphabet
validity. Separate profile and output-parameter hypotheses check
linearity. The generated code evaluates to the same tree as the
ordinary source evaluator and occurs in the exhaustive marker list.
No witness of encoding or marker placement is assumed.


When operand holes are traversed in a different order from the source
argument list, literal equality of detached argument lists is too strong.
The normalization theorem resolves this by ordering call arguments by
slot and preserving terminal child order. The normalized search theorem
for a presented TypedOp produces a code from independent readiness,
linearity and profile conditions, with exact operand values at each index.
This completes the automatic source-to-marker step on that interface;
the full chart/cover instantiation and polynomial time analysis for
Proposition 4.2 are not claimed.


### Executable fragment cover for semantically presented grammars

The recursive pruning relation is transitive even when a fragment
chooses a new root. Each operand of an independently well-formed source
application is a fragment of its expanded result. Consequently, the
finite recursive fragment cover, filtered by sort, is closed under
successful applications of any grammar satisfying the stated
source-readiness interface. The exact membership chart runs on this
cover. The address enumerator is proved sound for the same relation.
The finite recursive cover is not the polynomial address implementation;
its filter may run after exponentially many raw choices.


### Exact address-based ranked membership chart

Any structural pruning with a valid output rank at most k replays
from incomparable address marks whose distinct labels are precisely
the output parameters. Therefore the polynomial-count address list,
filtered by rank, equals the fragment relation. The address version
of GrammarSources.cover is executable, downward closed, and produces
a correct chart for the presented bounded-rank grammar.

The instrumented saturation has the same result as the existing
algorithm and makes at most one next-call per available cell.
The supporting polynomial bounds count chart cells, instantiated rule
applications, and rounds, not bit-level instruction counts or total
learning time. Uniform reconstruction-cover enumeration of contexts
and the full prefix-update bound of Proposition 4.2 remain open.

### Positive sample reconstruction checkpoint

`DecompositionUnion` constructs the actual monotone decomposition cover and its
computable enumeration from certified lists per example. It concatenates the
lists instead of comparing extensional functions. Finite sample lists use
computable sorting, not the noncomputable `Finset.toList`. `TreeSampleOrder`
supplies this order: a postorder code is injective by a stack decoder and
has exactly one token per expanded node.

`RankedDecomposition` generates the three code lists from address cuts, unary
marker enumeration, and bounded-arity marker enumeration at all ranked
fragments. It proves that an object substituted anywhere in a linear term
context is a physical fragment of the result. Applied to a witnessed rule
result, this also proves that the rule's code is enumerated at an available
fragment. It compiles the resulting hypothesis into the exact query chart
using the *same* source presentation assumptions, without supplying a second
per-hypothesis cover. `DecompositionSmoke.lean` executes this path on positive,
negative, empty and reordered samples with a concrete finite adapter.

Still partial for Proposition~4.2: the generic `SemanticDecoder` must be
instantiated for all simple template operations, including a proof that a
frozen one-hole term flattens to a unary template *on every argument*.
`extract_complete` exposes this remaining obligation in `Adequate.unary`;
it is not inferred from agreement on an observed positive. No end-to-end
polynomial bit/time bound is claimed.

### Bounded samples and legal alphabet checkpoint

`DecompositionBudget` proves polynomial list-size bounds for all three
executable sample candidate families in the **total expanded size** of
the finite sample, including the empty case. These are upper bounds on
the returned lists (including duplicates), not costs of all operations.

`UnaryContextBridge` reduces unary coverage to an ordinary source
presentation with equality of evaluated functions on every input.
The marker recovery is proved, not assumed. Under the explicit
adapter assumptions, the concrete reconstruction machine inherits
syntactic TxtEx convergence and the weighted semantic-locking bound.

`RankedAlphabet` isolates a necessary domain correction: a raw
`RankValue j` checks parameter labels only, not terminal arities,
so a call cannot be source-ready on every such value in general.
The alphabet-legal carrier is closed under ranked address extraction
and rank-one plugging. An ordinary unary presentation on this carrier
has checked marker recovery; the smoke suite includes a rank-one
function tested with two distinct contexts and a malformed-terminal
negative control. Next, migrate the generic typed input/operation
interface to the legal carrier (or prove invariants with the same
effect), prove flattening uniformly, and charge primitive running costs.
Proposition 4.2 is still partial.

### Legal-carrier grammar membership

`LegalGrammarChart` now runs the exact finite membership algorithm on the
ranked-alphabet carrier. Its `LegalOp.Source` asks only for static syntax
checks (terminal arities, argument keys, occurrence profile and output
parameters) and semantic agreement with the stated operation. Source
readiness on all legal operands is a theorem, not a field in the interface.
The verified chart handles an actual recursive rank-zero/rank-one
grammar with a two-operand application rule. This does not yet migrate
the unrestricted sample/reconstruction adapter or prove its general
unary flattening theorem; nor is it a costed end-to-end implementation.

### Proposition 4.1: canonical lift minimality

`LiftMinimal` defines total ground substitution at arbitrary parameter
rank on legal trees; no ordering assumption is made on the positions
of numbered holes. `CanonicalTreeEval` proves its compatibility with
ordinary terminal-algebra evaluation and proves that any extension
of the ground observer preserving the unary ground-test templates
factors onto the canonical term functions on realized types.
Preservation of those templates is the corresponding special case
of the typing homomorphism law. The same derivation fibres give the
typed-thickness inequality, with existence of caps for finite sorts,
nonterminals and type sets. The smoke test fills two rank-two trees
with differently ordered holes and verifies that their term functions
are distinguished by one input assignment.

### One-hole flattening: local symbolic specialization

`InstantiateCompose` proves fusion for the entire partial substitution
evaluator, including missing parameters, and associativity of the
substitution environments. `FreezeOperands` computes a symbolic source
expression by expanding fixed operands while leaving other calls intact.
The proven specialization is uniform: the same frozen expression
returns the same result under every extending environment in which the
original evaluates successfully. `FreezeProfile` verifies that pasting
a rank-correct linear nondeleting operand preserves every unresolved
call and external parameter exactly once (up to order). It uses
numbered parameters, not their physical order.

A rank-two test freezes a swapping operand around a still-symbolic call
and checks the resulting single syntax on two valuations. This is a
local step toward the full inductive flattening of sorted one-hole
terms. Closing Proposition 4.2 still requires composition along
arbitrary term-context paths, appropriate profile and legality
invariants, and an end-to-end cost proof.

### Arbitrary-depth semantic flattening

`NamedInstantiation` proves that every named argument of a legal,
linear and nondeleting operand is available after successful
substitution. This premise is indispensable: on malformed/deleting
operands, success need not certify the omitted argument. The key
order from source arguments is preserved by evaluation.

`OuterSubstitution`, `InlineSymbolic` and `InlineReadiness` verify
symbolic composition across nested calls. `FlattenLinear.linear_flatten_eval`
then obtains a single `Outer` expression for an arbitrarily deep
sorted one-hole term, on the legal ranked alphabet, from the
independent source syntax of each operation. It evaluates to the
same result and is source-ready for **every** legal input. A witness
only proves that the syntactic compiler succeeds, not agreement.

Still to prove: the resulting expression meets the global unary
occurrence profile (one call for slot zero of the original hole rank,
each output parameter exactly once). Source readiness is a local
checker and does not imply that profile. Then connect to the actual
sample reconstruction on legal values and cost the complete update.
Proposition 4.2 remains partial; coverage still 6/27.

### Full unary source profile and marker recovery

`FlattenLabels` derives the global output parameter profile from
successful evaluation and output rank, and proves that every surviving
call is to the marked operand at its correct rank.
`SubstMultiplicity` and `InlineMultiplicity` prove exact call-count
conservation: each template parameter consumes the matching argument
once, and every frozen sibling contributes zero calls. A fully
source-presented linear operation uses each original slot exactly once,
so each layer preserves the single marked occurrence.
`FlattenUnary.linear_flatten_unary` proves existence of an actual unary
source certificate at arbitrary depth, and
`linear_context_recovered` recovers it by the existing bounded marker
search. All equalities of contexts are extensional on legal inputs.
The concrete recursive grammar smoke test checks this result for two
composed layers. This closes the global-profile obligation above.
Still open for Proposition 4.2: wire the resulting context certificates
to the full executable learner on legal inputs, and prove an
end-to-end running-time bound. Coverage remains 6/27.
