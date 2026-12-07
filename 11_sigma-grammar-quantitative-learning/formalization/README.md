# Paper 11: proof verification

This package is checked against the English TeX blob
`c3dd7484b6659cdbdc5bbebde68bbb68322b0c9a` at revision
[`cf59c7e`](https://github.com/growupkuriyama-hub/Papers/commit/cf59c7edf803f1a6ef10f4142dbb3ba81b700e71).
It is a work in progress, not a certificate for the whole paper.

From this directory with Elan and the pinned Lean toolchain:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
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
- `P11/Witnesses.lean`: the simulation and exactness part of Theorem 3.5
  given the prescribed witnesses; witness construction and bounds remain.
- `COVERAGE.md`: manuscript-level accounting. A checked lemma is not credited
  to later statements merely because they use it. Native-code
  substitutability for unbounded levels is not yet formalized.

The prepend construction follows the one in Paper 10, generalized here
to semantic locking and arbitrary proper sublanguages. No proof holes
or custom axioms are introduced.
