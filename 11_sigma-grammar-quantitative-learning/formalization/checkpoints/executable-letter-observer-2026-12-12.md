# Executable letter-image observer interface

The verified word learner can be run using the images of the individual
letters and the finite observer's multiplication. It does not execute
the classical, proof-level definition of the fresh-identity extension.

* The free-monoid lift of the letter table is definitionally executable.
  Equality as a monoid homomorphism to the analytical extension is
  proved from agreement on each letter.
* The counted evaluator returns exactly that lifted value and carries
  one multiplication per input letter. Across **every** candidate pair
  of factors, both type evaluations together use at most \(2B^5\)
  multiplications, with \(B=\sum_{w\in K}(|w|+1)\) for the data.
  This is a reference count of multiplications, not a device timing.
* The exact evidence-degree theorem for the executable learner is
  instantiated at this finite-letter interface. Regression tests
  distinguish the old semigroup identity from the new empty-word
  identity, check the metered evaluation, and exercise a generated
  unseen word from the actual letter-image input.
* The remaining part of the learner's polynomial-time proof is a
  cost model covering table construction, data/label comparisons,
  set operations and the per-visit chart costs. The current evidence
  theorem and executable membership no longer depend on that proof.

Full build, 43 warning-as-error smoke files, and full axiom audit;
see [the build log](executable-letter-observer-2026-12-12.log).
No manuscript or PDF changes.
