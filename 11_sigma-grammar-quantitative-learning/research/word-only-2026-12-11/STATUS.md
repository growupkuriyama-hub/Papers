# Paper 11 word-only revision (December 11, 2026)

## Scope and recovery

Baseline: main 3b0e1782cbe5c754e394b5e5c37b2898ae3adc89
(English 34 / Japanese 32 pages). Result C, the full alias-extension
proof, the general many-sorted shortening theorem, and every prior
supporting section are preserved byte-for-byte in
[the complete bilingual archive](../../archive/pre-word-only-2026-12-11/),
with the old PDFs and the old alignment check. The active manuscript
now presents A and B: Theorems 4.2 and 5.1. The active sources no
longer contain the tree theorem or the general cancellation theorem.
Formalization and existing archives are unchanged; earlier
formalization coverage pins its prior manuscript, not this revision.

## Response to the six points

1. **The positive side is genuinely finer than LG.** The Introduction
   contrasts opposite behaviours with the same algebra (and points to
   a common-alphabet pair). A Brandt cycle gives arbitrarily many
   states and primitive periods longer than a letter. The bad fibres
   are periodic even though no one-letter name of their idempotents
   is needed; a parallel literal name changes the answer without
   changing the multiplication. This is a fixed-typing claim, not
   a claim about frequency in natural language. The table algorithm
   remains a polynomial test of the actual names and algebra.
2. **Two projects.** Result C is removed from both active manuscripts
   and preserved in the complete bilingual archive.
3. **General shortening.** The former theorem is not used. Sections
   2–3 are a self-contained word model, word reconstruction,
   representative-to-evidence proof, and repeat-update lock proof.
   The exponential ceiling uses a direct shortest typed path
   contraction, not a cancellation theorem. Repaired the old
   introductory wording about the shortest yield of X_0.
4. **Growing the vocabulary.** Only the simple word example remains:
   a different literal naming an existing value is evidence the
   multiplication table does not see. No extension-stability
   classification is claimed in the active manuscript.
5. **Degree.** The bound in Section 5 is O(U^(4 k_s + 4)) for the
   main reconstruction and lock, with the formula for k_s in the
   text. It is quadratic-logarithmic in observer size and not
   optimized. The proof accounts separately for normalization,
   two transducer stages, many-sentinel scales, the forest cut
   count and the minimum-ideal reduction. A simple dependency
   path in the original CFG, charging actual right-hand-side
   lengths, is needed to justify the O(U^2) shortest-positive
   bound before the two products. The factorial only affects a
   fixed-typing constant.
6. **Companion.** Corollary 5.5 alone invokes results of
   [arXiv v5](https://arxiv.org/html/1409.6247v5), with its own
   scope and an explicit public-version pin. Definition 6.1 and
   Lemma 6.2 there match the indicated normalized display.
   No identification of the operators, or bound on the older
   conservative learner's locks, is asserted. Earlier citations
   are attribution rather than proof dependencies.

The A/B fixed-alphabet coding, many-sentinel, factorization-forest,
and minimum-ideal mathematical arguments were retained, aside from
the explicit positive-normalization accounting and direct word
delivery of those arguments. The displayed size now consistently
charges one for the empty word. The unary-chain suffix-sharing lower
bound remains an observation about representations of words, not
a native branching classification.

## Verification

- LaTeX locally rebuilt both versions (English 23 / Japanese 21 pages),
  with no warnings, unresolved citations or references, or overfull
  or underfull boxes in the final logs. Visually reviewed front
  matter, motivation, and the proof/transfer pages.
- Alignment: 28 labels, 18 bibliography entries, 43 references,
  19 display equations. All recursively included English inputs
  are pinned.
- The word-reconstruction finite regression checked 134 typed
  finite targets and 981 finite-data cases, and separately checked
  an empty-word/recursive case and a deliberately nonsubstitutable
  negative control. This is a regression, not a substitute for proof.
- No changes to the AI declaration; author approval and submission
  remain pending. No public preprint replacement or external contact.
