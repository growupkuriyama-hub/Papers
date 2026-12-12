# Two-Hole Substitution and the Size of Positive Evidence

> **原稿は凍結（2026-12-13）。** 定理 2.1、3.1、4.1、6.2 などの結果は論文13（[`13_arity-and-positive-evidence/`](../13_arity-and-positive-evidence/)）に再構成して収録された。投稿候補は論文13とし、この原稿は単独では投稿しない。

Takayuki Kuriyama · Paper 12 · 13 December 2026

[Manuscript (PDF)](main.pdf) · [LaTeX source](main.tex) · [日本語の証明点検記録](AUDIT.ja.md)

## Result

For every fixed fan-out bound f ≥ 2 and every fixed finite semigroup typing, the manuscript proves polynomial evidence for reduced good MCFG presentations of languages satisfying typed tuple substitutability for **all arities from 1 to f**. Size and ordinary rule thickness are measured before typing. At fixed rank, Theorem 2.1(i) applies directly to the capped operator of the [MCFG compendium](../02-v4-fixed-s-mcfg/main.tex). This answers its local-group boundary question negatively, in particular at fan-out two and rank two. The proof uses the uniform reduction of Theorem 3.1 and the short completion argument of Theorem 4.1.

| Statement | Required conditions |
| --- | --- |
| A common bounded test language, Theorem 3.1 | Two-hole substitution alone, with no grammar assumption |
| Polynomial completion, Theorem 4.1 | Fixed finite family of regular slot constraints, all arities through f, no rank cap |
| Linear sample cardinality and polynomial update time, Theorem 2.1(i) | Fixed rank cap, fixed f and typing |
| Polynomial evidence at unrestricted rank, Theorem 2.1(iii) | A different operator, with no polynomial time claim |
| Boolean emptiness, Theorem 6.2 | Good MCFGs promised to satisfy the two-hole condition under supplied typings |

The [one-hole classification](../11_sigma-grammar-quantitative-learning/main.tex) is quoted for comparison. The new proofs do not use its upper or lower bound. The [regular skeleton work](../02-v5-mcfg-regular-skeletons/main.tex) supplies the antecedent for the traversal. No prior manuscript or formalization is updated by this draft.

## Verification status

AI-assisted research draft. The proofs were checked again in the drafting session. Independent review and formal verification remain outstanding. The accompanying code exercises local identities and cut accounting on finite instances. It does not certify the general theorems.

## Reproduction

Run from this directory with a current TeX Live installation and Python 3.10 or later. The replay uses the standard library and includes words up to length 84 in the table test.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
python3 checks/replay.py > /tmp/paper12-replay.txt
diff -u checks/replay.txt /tmp/paper12-replay.txt
```

The 85,755 local cases use all binary blocks of lengths 4 through 8, every qualifying pair of internal cuts and all intervening words up to length 3, for four typings. The separate experiments cover 2,400 guarded reductions, 3,570 stretches at different phases, and 1,864 repeated records across crossing and nested configurations. The cut fixtures deliberately admit a deletion. They test the transfer into the original word without assuming that it is minimal.
