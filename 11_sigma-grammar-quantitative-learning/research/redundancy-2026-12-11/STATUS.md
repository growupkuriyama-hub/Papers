# Redundancy revision · 2026-12-11

Base: main `e6e0d6da4570988d3d36cade7395e0d326bec103` (EN 24 / JA 22 pages).
Result: EN 23 / JA 21 pages. Statements of Main Theorem A and B are unchanged.
Both editions changed together; `japanese/check_alignment.py` passes.

## Removed

- Corollary 5.3 (Isolated letters): never referenced or used.
- Unary chains with shared suffix subtrees: Main Theorem A, Theorem 4.2
  (statement and proof) and Appendix A. Vestige of the archived subtree-DAG result.
- Helper labels for the four- and three-factor templates in the proof of
  Theorem 4.2: Definition 2.2 measures any CFG, so the templates with the
  terminal strings `C_i` already have size and ordinary thickness `O(n)`.
- The notation `tau^typ`; the notation key keeps three rows.
- The Brandt onto-typability paragraph of former §5.7 (duplicated the last
  sentence of former §5.6) and the same-alphabet `U_1` example of former §5.7.
- Golomb et al. (comma-free codes, comparison only) and the syntactic-lock remark.

## Merged

- `s_1` is now defined over `{a,b,c}` (a ↦ 1; b, c ↦ ζ), so `s_1` and `s_2`
  share the alphabet from §1.3 on; the intro shows directly that `a`
  represents `a^{2^n}` in `{a,b,c}^+`.
- Intro: the polynomial-evidence paragraph points to Definition 2.2; the
  “semigroup alone does not decide” and “only the companion corollary uses
  arXiv v5” statements each appear once; the B part of the proof ideas
  points to the overview of §5.
- `~_L` is defined once as a congruence in §2 and used in Prop. 3.2 and §5.1.
- New Lemma 2.3 (Contraction) replaces three ad hoc arguments
  (§4 worst case, §5.3, Prop. 5.4).
- New Lemma 2.4 (Adding representatives) replaces four restoration arguments
  (§5.3 twice, Prop. 5.4, completion of Theorem 5.2).
- Positive normal form moved from §5.2 to §2 and used by §5.2 and Cor. 7.1.
- Theorem 4.2 uses Lemma 3.5 for the filter and the required word
  instead of repeating its proof.
- The degree paragraph of §5 is folded into the completion of the proof.

## Mathematical simplifications

- Lemma 2.1: for an idempotent `e`, `eSe` is not a group iff `e ∉ K` iff
  some idempotent `z ≠ e` has `ez = ze = z`. Used to choose `z` in Theorem 4.2
  and to test badness in Proposition 6.1 via `K = S¹πS¹`.
- Theorem 4.2: primitivity of `X^ℓY` by Fine–Wilf (new reference).
- Lemma 5.1 (Consequences of (F)): former “algebraic reduction”, with the
  nilpotency argument stated through the Rees quotient `I_e/eKe`.

## Structure

- §5 order is now 5.1 repeated letters, 5.2 aligned blocks, 5.3 back to
  words, 5.4 minimal ideal + completion of Theorem 5.2.
- Former §§5.6–5.7 are §6 (Checking the criterion, with examples);
  former §5.5 is §7 (companion transfer).
- De la Higuera (1997) is now cited for polynomial characteristic sets,
  not for probabilistic sample complexity.

Lean coverage table renumbered in `formalization/COVERAGE_CURRENT.md`.
