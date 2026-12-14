# Coverage of the provisional final Paper 13 manuscript

Fixed source: [`eba36a2d71f91c1d87789194d2d67562c5e8165f`](https://github.com/growupkuriyama-hub/Papers/tree/eba36a2d71f91c1d87789194d2d67562c5e8165f/13_arity-and-positive-evidence).
The proof target does not drift when other work lands on `main`. The rows
below include every numbered theorem, lemma, proposition and corollary;
numbered examples are separated below. **Partial** means a reusable
result or proof component, not formal certification of the row.
**Open** means no current statement has been mapped yet. A row can be
marked **Complete** only when its Lean theorem matches the printed
hypotheses, conclusion and measures, with a named audit entry.

| Number | TeX label and result | Status | Correspondence / next gap |
| --- | --- | --- | --- |
| 2.1 | `lem:onecontext`: One context, one class | Complete | `P13.TupleContext.one_context_one_class`, `context_determines_length`, and `rectangle` hold for every arity. The condition and actual filling agree with the earlier APIs at arities one and two. Audited in `Audit.lean`. |
| 2.2 | `lem:nonadjacent`: Non-adjacency is a normal form | Open | No theorem at the current manuscript scope has been mapped. |
| 2.3 | `th:main`: Evidence | Partial | The one-hole word learner on arbitrary CFGs now has the current sharp upper bound under (F), with actual length-plus-one sample and semantic-lock costs `O_s(g^5*T_G^3)`, and coverage of (F) through the older one-hole qualitative comparison. The necessity now has the exact unpadded singleton-type rank-two family on the native presentation interface: `diagonal_required_word` verifies the unavoidable exponential word in (a)–(d), even when learner and operator success is only demanded on admissible rank-two presentations. The internal-class upper (a) is also checked for the full class via Corollary 7.2. The generic witness/sample bound and the exact text/locking transfer are now checked. The concrete several-hole MCFG reconstruction and its time/annotation bounds remain. |
| 2.4 | `th:completion`: Independent observation | Complete | `independent_observation_classification` proves all four equivalent assertions on the same exactly counted good-MCFG model, with a uniform rank-independent polynomial; `independent_observation_failure` verifies exponential class growth and the unique long completion on the linear-size, linear-thickness rank-two family. `restricted_identity_representatives` and `restricted_joint_representatives` verify the fixed bounded regular covers and the identity / metered representatives. |
| 3.1 | `lem:path`: Path commutativity | Open | No theorem at the current manuscript scope has been mapped. |
| 3.2 | `lem:idem`: Idempotents | Partial | `P13.Observation` checks exposed/all-tests and the safe ideal; audit the complete four-part statement. |
| 3.3 | `lem:restricted`: Restricted tests | Partial | `P13.Observation.exponential_outside_safe` gives the free-pair obstruction. The bounded regular cover outside the safe ideal in (c) is now verified by finite exposed-fibre roots and literal power-factor cuts. Audit the other parts against the whole numbered statement. |
| 3.5 | `th:test`: Uniform reduction | Complete | `P13.Collect.uniform_reduction_metered`: executable reduction, type/length/count/distribution preservation, one fixed bounded regular codomain, degree `k=|A|^c` for both the codomain and the quotient, and quadratic debit in the fixed-alphabet unit-cost list-cell model. The allowance is constant on the finite cut table; this is not a backend or wall-clock result. Audited in `Audit.lean`. |
| 4.1 | `lem:weight`: What a context determines | Complete | `P13.Completion.context_determines_weight` proves equal total weight for two typed occurrences in a positive shortest completion. Separate slot segmentations are permitted. The shared accepting context need not pass any independent test. Audited in `Audit.lean`. |
| 4.2 | `lem:height`: Annotated height | Complete | `P13.MCFG.ATree.exists_annotated_height_bound` constructs a run annotation on the same shortest parse and bounds every path by `N*q^(2*f)`. A repeated label gives a shorter yield or the same yield with fewer nodes. The epsilon-free slot-pattern NFA and the minimal-node tie-break for an actual shortest completion are connected in `shortest_parse_height`. Audited in `Audit.lean`. |
| 4.3 | `lem:move`: Moving powers | Complete | `P13.move_idempotent_powers`: any positive word of idempotent type with a fourth power occurring in the language licenses the two-hole switch across every positive gap and in every exterior. Checked in `Audit.lean`. |
| 4.4 | `lem:savings`: Postorder savings | Complete | `P13.MCFG.postorder_savings` verifies all three parts on an actual left-to-right postorder trace, with exact debits, distinct savings and frontier mass bounded by height times thickness. The same recursive height is attained by an annotated path. Audited in `Audit.lean`. |
| 4.5 | `lem:equal`: The residues determine the saving | Equal-saving and subtree bound verified | Equal finite records force equal savings on actual aligned resets. With production origins tracked through the frame, the bound applies to every actual subtree whose root is outside the marked ancestor set, without separately assuming avoidance. The marked-node charge establishes the whole-word bound (B) with the common finite record-space estimate. The concrete cover-set refinement remains bookkeeping for the supplementary remark, not a premise of (B). |
| 5.1 | `lem:crossing`: Crossing | Complete | `crossing_bound` selects a cut in each actual binary parse, applies one of the three consecutive cases, and proves crossing record injectivity via a successful one-piece graft. No uniform piece-length assumption. |
| 5.2 | `lem:return`: Returns at constant image size | Complete | `returns_at_constant_image` proves both consecutive bare intervals return to the initial type with zero-indexed endpoints, using the faithful right action on the fresh-identity extension and exactly `2*card(S)+1` sampled prefixes. `returns_in_minimal_ideal` discharges constant image size. |
| 5.3 | `lem:powers`: Distinct powers | Complete | `distinct_powers_of_le_period` checks any two indices in (1,\ldots,R), with `period` the least positive distributional return or infinity. It uses only one-hole substitution at the equal idempotent type. |
| 5.4 | `lem:exchange`: Exchange | Complete | `exchange_bound` combines actual displayed intervals, an injective map from outer-pair fibres to middle sites, and guarded crossing. Exactly the three paper hypotheses and numerical coefficient; integer coordinates can be shifted without changing any spacing (`shift_integer_sites`, `sites_span`). |
| 5.5 | `lem:sites`: Sites | Complete | `sites_with_literal_replay` gives the selected labelled and disjoint aligned sites with extra copies, the exact product count implying the displayed lower bound, and the actual simultaneous word with the same padded replacement on every chosen site. |
| 5.6 | `lem:period`: Local period | Complete | `local_period_cutoff` proves the manuscript cutoff for an arbitrary subtree in a successful parse. It attains the window minima and level maxima, proves strict descent with the actual guarded changes and exchange, and gives an explicit bound of the stated order with the actual number of image sizes. |
| 5.7 | `lem:width`: Width inside the ideal | Uniform bound complete; optional sharper cutoff open | `safe_width_bound` checks the whole width implication and the actual shortening of arbitrary disjoint factors with unchanged slot exteriors. The cutoff is the proved ordered-Ramsey budget on pairs in the fresh-identity extension, not the optional sharper factorization-forest estimate. A long subtree gives an actual designated factor. |
| 5.8 | `lem:decomp`: One decomposition | Complete | `slot_decomposition` gives a uniformly bounded list of fixed jointly idempotent powers and length-bounded fringes in the unchanged original slot. `replace_slot_power` gives the positive residue, preserving both distribution and test. `shortest_slot_bound` also proves the polynomial bound for a single shortest slot with the actual count of image ranks. |
| 6.1 | `lem:source`: Untyped source substitutions | Complete | `P13.Lower.SourceParser.source_substitution` checks the actual five-letter family with arbitrary empty/positive cuts, identical distributions, and the length-three bound for both distinct factors. |
| 6.2 | `lem:boundary`: Recognizing a boundary | Complete | `P13.Lower.boundary_word` synchronizes every literal occurrence of the displayed marker in the exact five-symbol encoding with both outer pads; no primitive-word assumption. |
| 6.3 | `lem:encoded`: Recovering whole subtrees | Complete | `P13.Lower.padded_substitutable` proves the exact five-token padded language is substitutable even for the trivial typing, with genuine physical cuts, full boundary-token recovery, and literal splice. `TestCode.subOne_target` specializes it to every substitution typing. |
| 6.4 | `lem:delete`: Deleting one type | Corrected scope verified; printed locking part refuted without nonemptiness | `P13.DeleteOutputType` checks finite-state filtering, the promise and characteristic-sample exclusion. It proves locking exclusion when the deletion admits a text, and certifies the empty-deletion counterexample under the manuscript convention. The intended lower-bound family has a nonempty deletion. |
| 7.1 | `prop:sorted`: Witness cost in a sorted signature | Complete | `selected_characteristic` verifies the name/rule witness samples for any sound selection containing these tests, including arbitrary membership-preserving observation transforms. `witness_length_cost` and `witness_count` give the precise stated size and count. |
| 7.2 | `cor:internal`: Internal classes and root types | Complete | `short_internal_classes` uses the actual shared short context and independently recovers the positive tuple; no derivability of the representative is required. `short_root_types` bounds realized positive sentence types, with a rank-independent polynomial. |
| 7.3 | `prop:ordinary`: The ordinary operator | Partial | The positive tuple signature and its context-closure law are checked on real good templates. The native MCFG membership chart is executable and exact, including cycles and a separate empty-word bit. The chart-space and rule-instance counts have the predicted polynomial bounds at fixed fan-out and rank. Local ordinary data-to-rule choices are exact and complete by testing lossless literal-block templates over the observed substring inventory, with polynomial row and name counts at fixed fan-out/rank. The complete finite test catalogue compiles to a native hypothesis with raw-data coverage and an executable exact query parser. Global comparison-language soundness and replay of one chosen test and root start are now verified. Short names for actual target label/type vectors and the common exteriors are now proved to exist, with a polynomial length and a label count. The ordinary compiler replays every target tree (including its real root) whenever the rule/name/start witness words are present. The finite sample's exact cost and end-to-end time remain. |
| 7.5 | `prop:reduced`: Reduced tests | Partial | The reduction preserves words and displays, typed name sizes, and costs the image of any finite bounded sample polynomially. Executable bounded-product enumeration and finite name/context enumeration have exact membership and cardinality bounds. A passing test gives a rank bound even with no cap. The native membership chart is exact. At a specified rank/sort, validated sparse templates and common-context name tests enumerate every passing reduced test with the exact data cutoff. A native compiler and parser are executable given the fixed bounded inventory; a passed rule has the same typed distribution in every compatible comparison language. Global comparison-language soundness and a concrete bounded-expression/regular-filter inventory with a data-driven uncapped rank are checked. The sparse grammar conversion, the precise witness transfer, and aggregate time are still separate. |
| 7.6 | `lem:texts`: From operators to learners | Complete | `forces_inclusion`, `identifies` and `cheapest_repeat` verify comparison-language inclusion, actual grammar stabilization, and locking by the sample listed once plus a cheapest repeated word with its exact cost. |
| 7.7 | `cor:labels`: Regular tuple labels | Open | No theorem at the current manuscript scope has been mapped. |
| 8.1 | `cor:one`: A one-sided bound | Open | No theorem at the current manuscript scope has been mapped. |
| 8.2 | `th:boolean`: Boolean tests under a two-hole promise | Open | No theorem at the current manuscript scope has been mapped. |
| 9.1 | `prop:graph`: Automaton-input criterion | Partial | Vendor closure was selected for the Paper 13 proofs, not the old diagnostic/tape package. Audit the current pair graph criterion and import only what is needed. |
| 9.2 | `prop:certificates`: Short certificates from a table | Open | No theorem at the current manuscript scope has been mapped. |
| 9.3 | `cor:intrinsic`: A test of regular languages | Open | No theorem at the current manuscript scope has been mapped. |
| A.1 | `lem:sh-rare`: Deleting one type | Open | No theorem at the current manuscript scope has been mapped. |
| A.2 | `prop:sh-linear`: Linear factor | Open | No theorem at the current manuscript scope has been mapped. |
| A.3 | `lem:sh-heavy`: Heavy antichains | Open | No theorem at the current manuscript scope has been mapped. |
| A.4 | `lem:sh-strings`: Short typed yields of strings | Open | No theorem at the current manuscript scope has been mapped. |
| A.5 | `th:sh-lg`: Local-group typings | Open | No theorem at the current manuscript scope has been mapped. |
| A.6 | `prop:sh-binary`: Quadratic data for a two-element semilattice typing | Open | No theorem at the current manuscript scope has been mapped. |
| A.7 | `cor:radix`: No uniform degree for independent tests | Open | No theorem at the current manuscript scope has been mapped. |
| B.1 | `lem:sh-sliding`: Sliding-factor maps are morphisms | Open | No theorem at the current manuscript scope has been mapped. |
| B.2 | `lem:sh-rees`: Sliding-factor coordinates | Open | No theorem at the current manuscript scope has been mapped. |
| B.3 | `th:sh-lgchar`: Local-group criteria | Open | No theorem at the current manuscript scope has been mapped. |
| C.1 | `prop:degree`: The diagonal estimate | Complete | `diagonal_representative_bound` gives a representative of the specified type and distribution of length at most `C*N^4*T^3` for every realized type in a positive binary CFG. `diagonal_degree_eight` and `diagonal_degree_eleven` also verify the appendix consequences for actual characteristic samples and semantic locks on arbitrary CFGs, with precisely distinguished rule-use and ordinary thickness. |

## Numbered examples

3.4 (The direction of a test); 3.6 (Two occurrences suffice); 3.7 (Crossing components); 7.4 (A long typed yield with a short representative). Examples are not included in the theorem count.
Convert the mathematically substantive claims into tests/theorems when
formalizing the supporting sections (especially the non-CFL crossing example).

## Work order

1. Match the current Theorem 3.5: transfer a loop with two occurrences,
   executable left-to-right collecting scan, distinct keys, suffix
   termination, one free exponent per key, and a counted implementation.
2. Build the MCFG model and checked product with a finite observer.
   Connect the height, reset and equal-record lemmas to multi-slot
   completions rather than treating them as assumptions.
3. Complete the current one-hole image-size descent and the
   independent-test obstruction. Attach the resulting bounds to the
   constructive learning and Boolean decisions.
4. Complete the appendix bounds, including the diagonal estimate
   `O_s(g^5 T^3)` (degree eight in `g+T`, not the prior degree 30),
   and check each final statement and build/audit all modules.
