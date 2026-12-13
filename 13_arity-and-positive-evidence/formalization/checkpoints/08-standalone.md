# Checkpoint 08: self-contained source migration

Copied the exact transitive closure of the five Paper 11 import roots
to Paper 13's formalization package. The 211 original Lean files are
byte-identical to the frozen source; the local aggregate file and
hash list record the scope. The previous path dependency was removed
from both the Lake configuration and lockfile. Mathlib retains its
previous pin. The frozen Paper 11 project is untouched.

The standalone check starts from a fresh copy of the Paper 13 sources
with an empty project build directory, the pinned external package
cache, and no neighboring Paper 11 directory. It rebuilds the copied
proofs, builds Paper 13, runs the regression tests, and audits its
exposed proof terms for new axioms and `sorryAx`.

The introduction revision at `ef42b56f` was checked against the prior
baseline. It describes the framework earlier and names the main
results A–D; it did not replace the uniform reduction statement or
the prefix-table target. The migration adds no new theorem coverage.
Continue with the finite-fuel prefix loop of checkpoint 07.

The 14 December restart completed that isolated build with pinned
Lean 4.19 and mathlib. All 211 SHA-256 checks, eight smoke files and
the axiom audit passed. The proof dependency has no symlinks; its
configuration and lockfile were compared against the isolated copy.
The baseline manuscript and numbered audit targets are now frozen in
[`COVERAGE.md`](../COVERAGE.md). In that revision Theorem 3.5 uses
the new two-occurrence left-to-right scan; this supersedes the older
prefix-loop work order above.
