# Integration roadmap

- **Initial release:** import the standalone core from the verified Paper
  11 snapshot and Paper 13, check namespace-only ports, build the public
  façade with warnings as errors, and smoke-test representative declarations.
- **Paper 09 port:** list-based word cuts, closure calculus, deletion/capture
  and nonempty refinement build on the pinned toolchain. The free-monoid
  bridge verifies equality of word distributions via singleton frames.
  The [historical bootstrap](https://github.com/growupkuriyama-hub/Papers/tree/aa58e5a98cb684a835981ef263466bdac6029c0d/KuriyamaMathlib)
  itself uses Lean 4.31.0-rc1 and is preserved.
- **Typed bridge complete:** positive word substitutability is equivalent
  to equality of singleton typed closures on overlapping pairs of the
  same type. A fresh empty-word value is proved distinct from every
  positive value. The list-only nonempty formulation is stable under
  refinement, and agrees with the all-word formulation when the empty
  value is fresh. A counterexample checks that sharing a frame alone
  does not suffice, even for a constant observation.
- **Historical Paper 02 CFG adapter complete:** the mirrored observation
  predicate is equivalent to the current nonempty singleton-closure
  condition for arbitrary observations. A verified unary example
  separates the nonempty and all-word conditions for an observer without
  a fresh empty value. The original Lean 4.31 constants are not linked.
- **Historical Paper 02 MCFG bridge complete at arity one:** componentwise
  tuple observations and the named-context/fill source definitions are
  ported. Every well-formed arity-one context is two-sided, with checked
  distribution and shared-context correspondence. No grammar or
  learning semantics was imported.
- **Next:** audit arity-one grammar derivation transfer separately, and
  keep any larger-fan-out claim separate from the context bridge.
- **Following:** inventory Paper 01/TCS #1 and the 02 CFG/MCFG sources
  listed in the bootstrap roadmap. Record toolchain and manuscript
  revision, exact declarations and any unproved bridge. Only then import
  generic libraries. Verify each paper consumer separately before changing
  its dependency or frozen snapshots.
- Keep paper-specific witnesses and end-to-end manuscript theorems in
  the papers. Promote reusable lemmas rather than copying every proof.
  Do not reopen Paper 11 verification or treat pending work as verified.
