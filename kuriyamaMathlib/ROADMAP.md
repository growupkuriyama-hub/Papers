# Integration roadmap

- **Initial release:** import the standalone core from the verified Paper
  11 snapshot and Paper 13, check namespace-only ports, build the public
  façade with warnings as errors, and smoke-test representative declarations.
- **Paper 09 port:** list-based word cuts, closure calculus, deletion/capture
  and nonempty refinement build on the pinned toolchain. The free-monoid
  bridge verifies equality of word distributions via singleton frames.
  The [historical bootstrap](https://github.com/growupkuriyama-hub/Papers/tree/aa58e5a98cb684a835981ef263466bdac6029c0d/KuriyamaMathlib)
  itself uses Lean 4.31.0-rc1 and is preserved.
- **Next:** compare the Paper 09 typed closure and the shared positive-word
  substitution semantics. Prove a typed adapter respecting the fresh
  empty-word value, before porting the larger CFG-dependent modules.
- **Following:** inventory Paper 01/TCS #1 and the 02 CFG/MCFG sources
  listed in the bootstrap roadmap. Record toolchain and manuscript
  revision, exact declarations and any unproved bridge. Only then import
  generic libraries. Verify each paper consumer separately before changing
  its dependency or frozen snapshots.
- Keep paper-specific witnesses and end-to-end manuscript theorems in
  the papers. Promote reusable lemmas rather than copying every proof.
  Do not reopen Paper 11 verification or treat pending work as verified.
