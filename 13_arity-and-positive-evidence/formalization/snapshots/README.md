# Local snapshot of reused Paper 11 proofs

The files under `../P11/` are unmodified project sources from
[`ef42b56f26a6a8d0a241cf566a6f59e668863e56`](https://github.com/growupkuriyama-hub/Papers/tree/ef42b56f26a6a8d0a241cf566a6f59e668863e56/11_sigma-grammar-quantitative-learning/formalization).
The source Git subtree is `5d18aba346e0ee55a908f8c4902276fd1c588ca2`.
Exactly 211 Lean modules are included: the recursive import closure of
the five roots listed in the local `../P11.lean`. That root file is an
aggregation file for this package, not a copy of Paper 11's full root.

`paper11.sha256` records the copied bytes, relative to the
formalization directory. On a system with `sha256sum`, run
`sha256sum -c snapshots/paper11.sha256` from there. It does not need
the original repo or Paper 11 directory.

Lean 4.19 and mathlib remain standard pinned dependencies, not research
sources shipped in this snapshot. No binaries, build cache, symlinks,
or modules only needed for the Paper 11 NL=coNL supplement were copied
into version control. New Paper 13 mathematics belongs under `P13/`;
this snapshot need not track unrelated changes to Paper 11.
