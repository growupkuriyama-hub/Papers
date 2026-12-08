# Paper 10 Lean formalization

Working branch `10/lean-formalization`; baseline `5c366398e93ac25307341dd1a99cc71b9bf3f903` (the current 20-page draft). The manuscript is unchanged by this project unless a mathematical correction is needed. Verified project changes may be merged into `main`. The English and Japanese manuscripts do not discuss this verification project.

Use the pinned Lean 4.19.0 toolchain and Mathlib revision. From this directory:

```sh
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Nat.Find Mathlib.Data.Set.Finite.Basic Mathlib.Data.Fintype.Prod Mathlib.Data.List.OfFn Mathlib.Logic.Equiv.List Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Fin Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
lake build
lake env lean Audit.lean
```

`Trees` defines ranked terms, expanded size, height, algebra evaluation, linear one-hole contexts, RTG derivability and minimum representatives. `Distribution` checks the common-context model and type filtering. `Evidence` gives positive texts, set-driven characteristic samples, locking sequences and the rare datum argument. `Filter` and `SingleTree` connect those arguments to regular tree languages. `Role` verifies the reversible grammar lemma, and `Conjunction` verifies the evaluation-map calculation used in rooting; `TwoHoles` completes normalization of two-hole contexts, including realizability. `ZeroProduct` and `Conjugation` prove the supporting finite-group lemmas. `Pumping` proves substitution in derivations, exact node accounting, and no repetition of a state–type pair along a minimum witness. These are not yet the full upper or lower bounds. See [theorem map](THEOREM_MAP.md), [roadmap](ROADMAP.md), and [resumption instructions](RESUME.md).

