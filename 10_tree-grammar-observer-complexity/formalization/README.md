# Paper 10 Lean formalization

Working branch `10/lean-formalization`; baseline `5c366398e93ac25307341dd1a99cc71b9bf3f903` (the current 20-page draft). The manuscript and main are unchanged.

Use the pinned Lean 4.19.0 toolchain and Mathlib revision. From this directory:

```sh
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Nat.Find Mathlib.Data.Set.Finite.Basic
lake build
lake env lean Audit.lean
```

`Trees` defines ranked terms, expanded size, height, algebra evaluation, linear one-hole contexts, RTG derivability and minimum representatives. `Distribution` checks the common-context model and type filtering. `Evidence` gives positive texts, set-driven characteristic samples, locking sequences and the rare datum argument. These are not yet the full lower bound. See [theorem map](THEOREM_MAP.md), [roadmap](ROADMAP.md), and [resumption instructions](RESUME.md).
