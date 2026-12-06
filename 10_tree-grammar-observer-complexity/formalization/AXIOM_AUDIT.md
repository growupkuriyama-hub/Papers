# Axiom audit

Lean v4.19.0. Reproduce with `lake env lean Audit.lean`. No custom axiom or native decision procedure. Exact output:

```text
'P10.Term.nodes_pos' depends on axioms: [propext, Quot.sound]
'P10.Context.eval_fill' depends on axioms: [propext, Quot.sound]
'P10.Context.fill_preserves_type' depends on axioms: [propext, Quot.sound]
'P10.RTG.minimum_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.RTG.minimum_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.RTG.minimum_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.Context.fill_compose' depends on axioms: [propext, Quot.sound]
'P10.distribution_node_congruence' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.typeFilter_preserves_substitutability' depends on axioms: [propext, Quot.sound]
'P10.prepend_isText' depends on axioms: [propext, Quot.sound]
'P10.prefix_prepend' depends on axioms: [propext, Quot.sound]
'P10.charSample_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.locking_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.RTG.lang_refine' depends on axioms: [propext, Quot.sound]
'P10.regular_filter' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.Term.code_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.exists_text_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.singleTree_filter' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.singleTree_characteristic' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.singleTree_locking' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.relative_conjunction_root_algebra' does not depend on any axioms
'P10.RTG.unique_state' depends on axioms: [Quot.sound]
'P10.RTG.hole_role' depends on axioms: [propext, Quot.sound]
'P10.RTG.role_lemma' depends on axioms: [propext, Quot.sound]
'P10.Rooted2.eval_fill' depends on axioms: [propext, Quot.sound]
'P10.TwoContext.fill_split' depends on axioms: [propext]
'P10.TwoContext.eval_split' does not depend on any axioms
'P10.TwoContext.relative_root' depends on axioms: [propext, Quot.sound]
'P10.prod_block_of_equal_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.noncommutative_zero_product_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.group_card_zeroProductBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.davenport_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.davenport_le_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'P10.RTG.role_lemma_untyped' depends on axioms: [propext, Quot.sound]
'P10.conjugated_switches' depends on axioms: [propext]
'P10.ordered_word_switch' depends on axioms: [propext, Quot.sound]
```
