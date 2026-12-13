# Paper 13 Lean formalization

The target is the [provisional final manuscript at `eba36a2d`](https://github.com/growupkuriyama-hub/Papers/tree/eba36a2d71f91c1d87789194d2d67562c5e8165f/13_arity-and-positive-evidence).
The manuscript and PDFs are not modified by formalization. See
[COVERAGE.md](COVERAGE.md) for current theorem numbers, verified
components, and exact statements still open.

## Reused proofs and current work

`P11/` is a byte-for-byte, local snapshot of the transitive Lean
imports from the frozen Paper 11 proof development. It is part of this
Lake package. The `P11` namespace is retained so existing proof terms
keep their names. It is not a cross-project import or a linked checkout.
The fixed-tape NL=coNL supplement is not in this snapshot.
See [provenance and integrity](snapshots/README.md).

The previous checkpoints certify the safe ideal and an observation
obstruction, the earlier three-occurrence uniform reduction and its
bounded shape, and a transferred one-hole diagonal result with degree
30. None of those alone certifies the revised two-occurrence scan,
the degree-eight evidence bound, or the MCFG and independent-test
theorems in the current manuscript.

## Build and audit

From this directory with Lean (Elan) and Git installed:

```sh
lake exe cache get    # optional mathlib cache for a fresh checkout
sh check.sh
```

The toolchain and mathlib are pinned in `lean-toolchain` and
`lake-manifest.json`. No sibling paper directory is required. The audit reports
standard Lean axioms and rejects `sorryAx`; the smoke tests complement the proofs.

See [the starting checkpoint](checkpoints/01-start.md) [the two growth interfaces](checkpoints/02-growth.md), [lexicographic normalization](checkpoints/03-lexicographic.md), [the bounded regular codomain](checkpoints/04-bounded-regular.md), [executable move search](checkpoints/05-move-search.md), [the verified cut selector and move oracle](checkpoints/06-selected-move.md), [the prefix-table state bound](checkpoints/07-prefix-fuel.md), and [the standalone source migration](checkpoints/08-standalone.md).
