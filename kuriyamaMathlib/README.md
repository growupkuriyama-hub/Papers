# KuriyamaMathlib

A standalone Lean 4 research library for formal languages and grammatical
inference. The repository directory is `kuriyamaMathlib/`; the Lean import
is `KuriyamaMathlib`. This is not an official part of mathlib.

## Initial modules

| Layer | Reusable material |
| --- | --- |
| `Foundation` | Typed many-sorted operations and grammars, grammar refinement preserving the filtered language, linear contexts and distribution congruence, characteristic samples and semantic locking, positive-word typing, local corners, minimal ideals, commutative fibres and the local-group implication |
| `TypedWords` | Positive one-hole and two-hole substitutability and refinement; observation tests, safe ideals, and the all-tests specialization |

These 12 modules are namespace ports of a closed dependency set at the
final Paper 13 source revision, including the already verified Paper 11
snapshot. No paper files were changed, and consumers of those snapshots
are not switched to this package. The libraries can coexist: the new
declarations do not occupy the `P11` or `P13` namespaces.

## Build and check

With Elan and the toolchain installed, from this directory:

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Smoke.lean
python3 scripts/verify_sources.py
```

Use `import KuriyamaMathlib` or import a specific module. The build
pins Lean 4.19.0 and the mathlib revision in `lakefile.toml`; it needs
no sibling paper package. Source verification additionally requires the
pinned Papers commit in the Git checkout (not just a source tarball).
[SOURCE_MAP.tsv](SOURCE_MAP.tsv) records the original paths and SHA-256
hashes. Namespace changes are checked mechanically against those originals.

See [ROADMAP.md](ROADMAP.md) for the separation between imported proofs,
historical artifacts, and planned work.
