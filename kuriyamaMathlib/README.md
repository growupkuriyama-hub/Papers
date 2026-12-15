# KuriyamaMathlib

A standalone Lean 4 research library for formal languages and grammatical
inference. The repository directory is `kuriyamaMathlib/`; the Lean import
is `KuriyamaMathlib`. This is not an official part of mathlib.

## Initial modules

| Layer | Reusable material |
| --- | --- |
| `Core`, `Distribution` | List-based word cuts, polar operators, typed closure and deletion/capture from Paper 09; exact bridges from singleton frames and typed closures to free-monoid word distribution and positive substitutability |
| `Foundation` | Typed many-sorted operations and grammars, grammar refinement preserving the filtered language, linear contexts and distribution congruence, characteristic samples and semantic locking, positive-word typing, local corners, minimal ideals, commutative fibres and the local-group implication |
| `TypedWords` | Positive one-hole and two-hole substitutability and refinement; observation tests, safe ideals, and the all-tests specialization |

The 12 Foundation and TypedWords modules are namespace ports of a closed dependency set at the
final Paper 13 source revision, including the already verified Paper 11
snapshot. No paper files were changed, and consumers of those snapshots
are not switched to this package. The libraries can coexist: the new
declarations do not occupy the `P11` or `P13` namespaces.

Six legacy modules are ported from the Paper 09 bootstrap (five verbatim;
one drops an unused historical TCS #1 alias and narrows its import). A
Lean theorems bridge the list-based and free-monoid representations.
In particular, positive-semigroup substitution is equivalent to equality
of singleton typed closures for same-type words sharing an accepting
frame. The distinguished empty type is provably fresh, even when the
original semigroup already has an identity.
See [LEGACY_SOURCE_MAP.tsv](LEGACY_SOURCE_MAP.tsv) for provenance.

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
hashes. The two kinds of ports are checked mechanically against those originals.
If you do not have the historical source commit locally, fetch
`kuriyama-mathlib/bootstrap` from the Papers remote before running the script.

## Historical Paper 02 CFG adapter

`KuriyamaMathlib.Distribution.LegacyCFG` mirrors the bodies of
[Paper02CFG.lean at aa58e5a](https://github.com/growupkuriyama-hub/Papers/blob/aa58e5a98cb684a835981ef263466bdac6029c0d/KuriyamaMathlib/KuriyamaMathlib/Paper02CFG.lean)
(blob `2ca2e8bd00adf0d5a932402e952f572e720655dd`) and the two
[TCS #1 context predicates at ecc6209](https://github.com/growupkuriyama-hub/tcs1-lean-formalization/blob/ecc6209fa38ade5f987cab31ca2f3b8250a34a94/LeanCfgProject/TCS1/FixedHSubstitutability.lean)
(blob `7fd252daf5f0abcaa9a1c05ae5eafc94bffb90de`). The two substituted
words must be nonempty and the surroundings may be empty. No multiplication
or fresh empty-word observation is assumed. The equivalence is checked on
the new package's Lean toolchain using those mirrored definitions; it
does not link against the archived Lean package or establish the Paper 02
classification theorems.

See [ROADMAP.md](ROADMAP.md) for the separation between imported proofs,
historical artifacts, and planned work.

## Historical Paper 02 MCFG adapter

`KuriyamaMathlib.Distribution.LegacyMCFG` ports componentwise observation
and refinement from [Paper02MCFG.lean at aa58e5a](https://github.com/growupkuriyama-hub/Papers/blob/aa58e5a98cb684a835981ef263466bdac6029c0d/KuriyamaMathlib/KuriyamaMathlib/Paper02MCFG.lean)
(blob `e7b45f513bdb1968fd05d85c5894e344341fb517`); the tuple alias is
expanded to its original `Fin d → List α` representation. The raw named
context, all three well-formedness conditions, and total filling
definitions come from [MCFG/Basic.lean at aa58e5a](https://github.com/growupkuriyama-hub/Papers/blob/aa58e5a98cb684a835981ef263466bdac6029c0d/KuriyamaMathlib/KuriyamaMathlib/MCFG/Basic.lean)
(blob `a3173a9745c1f7ce3df8e632129aca72d0d38d82`).
The copied definitions retain Takayuki Kuriyama's copyright notice;
see the [Apache 2.0 text](licenses/Apache-2.0.txt) for this port.

For arity one, every well-formed named context consists of one hole
between two terminal chunks. The port proves the fill equation and
transfers both equality of distributions and existence of a common
accepting context to the ordinary CFG definitions. This does not import
the historic grammar derivation, fan-out classification, or learning results.
