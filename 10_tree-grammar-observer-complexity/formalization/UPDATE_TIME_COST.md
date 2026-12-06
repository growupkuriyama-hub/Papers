# Update time: what the checked implementation model covers

**Current status:** `P10.Reconstruction.updateTime_exact` verifies the proposition end to end for the deterministic word-RAM implementation using a bit trie. It takes ordinary trees, establishes exact grammar up to injective decoding of emitted state identifiers, and includes the linear compiler budget. The work model meters RAM operations, not native Lean runtime. Open-gap statements below describe earlier milestones only.

## Historical milestones

Proposition 4.3 has two logically separate claims. The rules bound is
checked by a surjection from occurrence rows onto the reconstruction rules.
The time argument is for an indexed implementation, not a procedure that
materializes every context as a separate tree.

`P10.Reconstruction.subtreeKey_injective` proves the exact bottom-up key
comparison, conditional on equality of already-interned child identifiers.
`extend_eq_iff_id_and_frame` proves the exact top-down comparison: two
nonroot contexts are equal precisely when their parent-context identifiers,
root symbols, hole positions and other-child identifiers agree. The empty
context receives a distinguished separate identifier. The latter is
essential to distinguish a root occurrence from a key with a nonempty frame.
`bucketStarPlan_classes` proves that one edge per occurrence to a chosen
representative of its (context, type) bucket has exactly the same equivalence
closure as the original pairwise relation. `bucketStarPlan_length` proves
that this is exactly the total occurrence count, including redundant loops
or repeated edges; they need not be removed for the stated bound.

For a constructive implementation, traverse in postorder to intern
subtrees and compute types, then in preorder to intern contexts. A
balanced comparison dictionary for each of subtree keys, context keys, and
bucket keys receives at most one request per occurrence per dictionary.
Subtree keys have at most r+1 cells, nonroot context keys at most r+2 cells,
and bucket keys are pairs. A dictionary comparison is therefore O(r+1)
word operations; a balanced search takes O(log(n+2)) comparisons.
Evaluation, key creation, and copying representatives into rules have
O((r+1)n) work for the fixed table observer. A union-find with union by
rank has O(log(n+2)) worst-case work per operation even without path
compression; membership and final class labels take O(n) such operations.
The length-0 case is separate. The resulting bound is
O((r+1)n log(n+2)), with no hashing assumption.

The verified key/edge theorems do not verify the memory layout,
balanced dictionary, or union-find implementation and their costs in Lean.

`P10.Reconstruction.SizeForest` now supplies a checked size-doubling link and a root query that reaches a fixed point within `Nat.log2 n`. `link_sizes_bounded_by_carrier` states the capacity bound for disjoint components. Preservation of the actual component-size/root relation across an entire edge stream is still separate.

`indexedBucketEdges_compute_classes` now checks the exact final state classes under the complete edge stream, with an explicit index equivalence. The accepted links preserve exact component sizes. `meteredUnionRun_exact` charges two logarithmic root walks and constant-size accesses per edge. The remaining formal gap is the deterministic balanced dictionaries (and composing their work with this graph phase).

`runFlatLearner_standard_work` bounds the executable passes and graph stage for a fixed-signature word-RAM, not native Lean wall-clock time. Both trie accesses and weighted unions are deterministic. `fixedLearner_observed_classes` verifies the same class quotient for certified flat occurrence data and computed observer values; the flattening certificate and identification of emitted start/rule streams with the fixed-register model remain the semantic refinement gap.

The new `runCertifiedFlatLearner` performs the verified register passes directly. `runCertifiedFlatLearner_standard_work` meters that same implementation; `runCertifiedFlatLearner_output_exact` certifies its emitted grammar with injective decoding on used state codes. This closes the rule/start refinement for correct flat input; it does not certify input flattening.

`emitForest_meter` and `emitForest_linkCount` verify linear emission work and exact raw sizes; `emitForest_ordered` verifies strictly later parent indices. `compileFlatSample` and `runTreeLearnerChecked` are executable with validation. Validation completeness, reference-layout equivalence, and the final materialization charge are still open.

`compileFlatSample_work` adds the materialization charge. `compileFlatSample_total` discharges validation, `toCheckedFlat_fields` identifies stored raw symbols/children, and `emitForest_parents_exact` identifies stored raw parent links. The only open refinement is equality of each raw occurrence row/link with the reference tree position and its context; neither the emitter cost nor structural validation is open.
