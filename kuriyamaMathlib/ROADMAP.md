# Integration roadmap

- **Initial release:** import the standalone core from the verified Paper
  11 snapshot and Paper 13, check namespace-only ports, build the public
  façade with warnings as errors, and smoke-test representative declarations.
- **Next:** port Paper 09's word cuts and typed closure calculus from the
  [historical bootstrap](https://github.com/growupkuriyama-hub/Papers/tree/aa58e5a98cb684a835981ef263466bdac6029c0d/KuriyamaMathlib).
  That branch uses Lean 4.31.0-rc1 and a pinned TCS #1 package; it is not
  build-compatible by assumption. First isolate the legacy word/context
  representation; compare it with the new interfaces using proved
  adapters rather than equating types or assumptions by name.
- **Following:** inventory Paper 01/TCS #1 and the 02 CFG/MCFG sources
  listed in the bootstrap roadmap. Record toolchain and manuscript
  revision, exact declarations and any unproved bridge. Only then import
  generic libraries. Verify each paper consumer separately before changing
  its dependency or frozen snapshots.
- Keep paper-specific witnesses and end-to-end manuscript theorems in
  the papers. Promote reusable lemmas rather than copying every proof.
  Do not reopen Paper 11 verification or treat pending work as verified.
