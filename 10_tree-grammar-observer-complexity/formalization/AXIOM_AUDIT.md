# Axiom audit

Lean v4.19.0. Run `lake env lean Audit.lean` to reprint dependencies. All 13 initial declarations use only subsets of `propext`, `Classical.choice`, `Quot.sound`. No native-evaluation proof or custom axiom is used.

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
```
