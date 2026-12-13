# Paper 13 Lean formalization

Scope: *The Arity of Substitution and the Size of Positive Evidence*,
[initial manuscript baseline 0a1467fa](https://github.com/growupkuriyama-hub/Papers/commit/0a1467fa90db4bf1d28349d5b6f35f671b100573).
This is a separate Lean project. The manuscript and PDFs are unchanged
by these Lean checkpoints. The subsequent
[review revision cfbc5a66](https://github.com/growupkuriyama-hub/Papers/commit/cfbc5a66)
keeps the local rewrite and bound used below and spells out the
prefix-table algorithm. Its MCFG non-adjacency normalization is not
yet formalized.

## Reused proofs and new work

The in-repository Lake dependency `paper11` refers to the frozen
Paper 11 proof sources, not to its local build artifacts. This keeps
one source of truth without restarting Paper 11's verification.
The import list is selective: the supplementary fixed-tape
NL=coNL development is not a Paper 13 dependency.

| Manuscript item | Lean status |
| --- | --- |
| §2, exposed idempotents and safe ideal | Checked: positivity of the observation context argument, greatest two-sided ideal avoiding exposed idempotents, minimal ideal containment, all-tests equivalence. |
| §3, one-hole distinction and joint typing | Checked: singleton languages separate distinct literal words, the two-hole promise survives refinement by the product typing, and failure at an exposed idempotent yields exponentially many distinct one-hole spellings of one type. |
| §3, Uniform reduction, local move (M) | Checked: a third unchanged occurrence licenses both directions of both local rewrites; type and length are preserved. The exact internal-position pigeonhole also supplies a legal cut in every block of manuscript length. Length, letter counts, both agreed typings and two-hole distributions extend along any decreasing rewrite sequence. Existence of an irreducible, heredity by factors, and the local periodicity forced at any eligible triple are checked. The global aligned scan, the exact regular-expression description, and a polynomial bound on the number of available representative words are also checked. The executable selector succeeds on every full block. The single-move oracle is sound, and its failure certifies the bounded shape of the input. Shorter-prefix reductions preserve strict descent after a move, and the finite set of prefix-table states has a computable polynomial bound. The full polynomial-time algorithm is still open. |
| Thm 2.2, one-hole diagonal | The Paper 11 qualitative CFG classification and the executable degree-30 characteristic/locking result are transferred with the equivalent all-tests hypothesis. The new degree-29 argument and the exact Paper 13 presentation bounds are not yet certified. |
| Independent test completions, two-hole MCFG evidence, Boolean decisions, and shape of the bound | Open in this project. |

No coverage row implies that the surrounding numbered theorem is fully checked.

## Current manuscript numbering (14 December 2026)

The table above uses the section and theorem numbers of the manuscript at the time of each checkpoint. The Lean sources are unchanged. In the current manuscript the rows correspond to the following items: exposed idempotents and the ideal $I$ are defined in §2.4 and treated in Lemma 3.3; the one-hole distinction and the exponential spellings are §3.1 and Lemma 3.3(d); the uniform reduction is Theorem 3.5; the former Theorem 2.2 (evidence) is Theorem 2.3, and the former Theorem 2.1 (independent observation) is Theorem 2.4. The Lean development supplements the written proofs and does not replace any of them.

## Build and audit

From this directory with Lean (Elan) and Git installed:

```sh
lake exe cache get    # optional mathlib cache for a fresh checkout
sh check.sh
```

The toolchain and mathlib are pinned in `lean-toolchain` and
`lake-manifest.json`. The dependency requires the sibling Paper 11
directory from the same repository checkout. The audit reports standard
Lean axioms and rejects `sorryAx`; the smoke tests complement the proofs.

See [the starting checkpoint](checkpoints/01-start.md) [the two growth interfaces](checkpoints/02-growth.md), [lexicographic normalization](checkpoints/03-lexicographic.md), [the bounded regular codomain](checkpoints/04-bounded-regular.md), [executable move search](checkpoints/05-move-search.md), [the verified cut selector and move oracle](checkpoints/06-selected-move.md), and [the prefix-table state bound](checkpoints/07-prefix-fuel.md).
