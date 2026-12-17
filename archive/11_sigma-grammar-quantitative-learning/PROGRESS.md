# PROGRESS

## Local periods and a uniform degree · 2026-12-13

Section 5 and Appendices C–D now give a direct interval proof. Lemma 5.1 supplies simultaneous group returns for both short codes and the width bound. Lemma 5.3 bounds the smaller of a repetition length and its distribution period in any interval of an extremal typed parse. The two evidence costs have degree at most 30 independently of the fixed typing. [Proof audit and scope of the existing Lean checks](research/local-period-2026-12-13/STATUS.md) · [previous edition](archive/pre-local-period-2026-12-13/).

## Lemma 5.3 and Proposition 5.4 made explicit · 2026-12-13

- Following the TCS #1 round-1 reports (R1.29, R1.13 and E.1 for explicit statements and complete arguments; R1.2, R1.32, R2.4 and R2.9 against length and fragmentation), Lemma 5.3 now states \(a^j\equiv w\) with \(j\le c\,\Gamma_0^{d_s}\) and defines the guard condition by non-overlapping occurrences. Proposition 5.4 now states the bound \((1+4|K|^2N|\mathsf S^\sharp|)T\) for a yield of the augmented grammar and proves it with the intrinsic argument of the Lean proof instead of Rees coordinates (numbering unchanged). Appendix C is split into Claims 1–7 and fills the gaps found in a line-by-line check: no consistent choice of best pure derivations is needed, \(m\ge3\), nonempty distributions in the distance closure, the gap-node count, \(V'>\delta_0\) and \(|V'-V_*|<Q\) in the exchange, and the record count. No change to the mathematics or to the degree. Both editions; `check_alignment.py` re-pinned and PASS; local builds EN 28 / JA 27 pages, no warnings. [Decision and checks](research/revise-5.3-5.4-2026-12-13/DECISION.md), [line-by-line review](research/revise-5.3-5.4-2026-12-13/PROPOSAL.md), [predecessor sources](research/revise-5.3-5.4-2026-12-13/before/).

## Lemma 4.1 and Theorem 4.2: short main text, full proofs in Appendix B · 2026-12-12

- Following the TCS #1 round-1 reports (R1.2, R1.31–R1.33, R2.4, R2.11), §4 now states Lemma 4.1 with the dichotomy "x = y or both varied", explains only how the parser differs from the one for the bracketed family of TCS #1 (Proposition 6.4), and gives Theorem 4.2 with explicit constants (|w_n| = κ(3·2^n−2), size ≤ (5n+1)(2κ+3), thickness ≤ (2n+1)κ) and code properties (C1)–(C3). The complete proofs (Steps 1–7 and Lemma B.1, Claims 1–6) are in the new Appendix B. Primitivity now uses the prefix-comparison argument checked in Lean; Fine–Wilf is no longer cited. No change to the mathematics. Both editions; `check_alignment.py` re-pinned and PASS; local builds EN 28 / JA 27 pages, no warnings. [Status and checks](research/lower-appendix-2026-12-12/STATUS.md), [predecessor](archive/pre-lower-appendix-2026-12-12/).

## "Why go beyond local groups?" reordered · 2026-12-12

- The paragraph now draws the conclusion where it follows: \(s_1\) and \(s_2\) share \(U_1\), so the multiplication table alone does not decide and the answer depends on the letter assignment. The Brandt sentence is a separate point: (F) does not require a single unmarked letter. Both editions; `check_alignment.py` re-pinned and PASS; local builds EN 25 / JA 24 pages, no warnings.

## BUNF terminology from TCS #1 · 2026-12-12

- "Binary form" is now the binary--unit--nullable normal form (BUNF) of TCS #1 (arXiv v5, Definition 6.1); the Japanese edition uses TCS #1's 二分・単位・空語標準形（BUNF）. The binarization and thickness sentence compares with arXiv v5, Proposition 7.3. "Positive binary form" is now positive BUNF (空語規則のない BUNF); its construction and positive-yield bound stay in the paper, since TCS #1 keeps nullable rules. Uses in §§2, 5, 6, 7 and Appendices A–B renamed in both editions. `check_alignment.py` re-pinned and PASS; local builds EN 25 / JA 24 pages, no warnings.

## Proof ideas tied to (F) in §1.4 · 2026-12-12

- The Proof ideas paragraph now says where each proof's material comes from: a failure of (F) yields the two noncommuting words of one transient idempotent type used as code pieces in A, and (F) makes every word of such a type a power of one word, whose long powers B shortens. Both editions; `check_alignment.py` re-pinned and PASS; local builds EN 25 / JA 24 pages, no warnings.

## Mod-m sentence in §1.3 · 2026-12-12

- The sentence contrasting counting markers modulo \(m\) with \(U_1\) now says why no information is lost for good (adding further markers returns to any residue) instead of "an operation with an inverse", which suggested removing markers. The next sentence says \(U_1\) is the simplest typing that loses information *for good*, since counting modulo \(m\) also forgets the exact count. Both editions; `check_alignment.py` re-pinned and PASS; local builds EN 25 / JA 24 pages, no warnings.

## Learnability attributed in §1.2 · 2026-12-11

- §1.2 states, as TCS #1 does, that learnability is known: with the nonempty fibres of \(s\) as sorts, Yoshinaka's framework gives identification in the limit (Yoshinaka 2015, Theorem 1 and Lemma 3), and TCS #1 gives an explicit construction for a given typing. Proposition 3.4 restates this in the form needed for the evidence bounds and is not claimed as new. Both editions; `check_alignment.py` re-pinned and PASS.

## Definition, learner and learnability in §1.2 · 2026-12-11

- §1.2 displays the definition of \(\sim_s\)-substitutability, sketches the learner in three lines (factors of the data, transitive same-type merges in a common context, rules \([uv]\to[u][v]\), \([a]\to a\), start classes \([d]\); Definition 3.1), and states that the text learner identifies every nonempty \(\sim_s\)-substitutable CFL in the limit (Proposition 3.4), so the question is the amount of data. Formal versions stay in §§2–3. Both editions; local builds EN 23 / JA 22 pages, no warnings; `check_alignment.py` re-pinned and PASS.

## Minimal ideal glossed in Lemma 2.1 · 2026-12-11

- Lemma 2.1 now says in parentheses what the minimal ideal is (the smallest nonempty set with \(\mathsf SK\subseteq K\) and \(K\mathsf S\subseteq K\)), why it exists (intersection of all such sets, nonempty because the product of two lies in both), and what it means for words (a factor of type in \(K\) forces the whole word into \(K\)). The proof notes \(e\mathsf Se\subseteq K\) for \(e\in K\). Both editions; `check_alignment.py` re-pinned and PASS.

## Notation and introduction polish · 2026-12-11

- The extension of \(s\) to the empty word is written \(\widehat s:\Sigma^*\to\mathsf S^\sharp\), as in TCS #1, in place of \(h\) (both editions): \(\mathsf{Rec}^{\mathrm{bin}}_{\widehat s}\), \(G^{\widehat s}\), \(n_{\widehat s}\), \(r_{\widehat s}\), \(\tau^{\mathrm{typ}}_{\widehat s}\), \(\tau^{\mathrm{rep}}_{\widehat s}\). No typing is written \(h\).
- Introduction: no symbol before its definition (typed thickness and the word reconstruction are named in words); the sentence on proof-side sample construction removed; "can require exponential evidence" for two neutral letters; Organization mentions §5.5 (only part using TCS #1) and Appendix B. §2 says positive means nonempty.
- Local builds: English 24, Japanese 22 pages, no warnings. Japanese synchronized; `check_alignment.py` re-pinned and PASS.

## Readability revision · 2026-12-11

- Both editions now give a six-step proof of periodic shortening and an explicit convergence argument. The proof of the degree estimate is in Appendix B and no proof is deferred to an external supplement.
- No change to A, B, or the learner's update rule; the archive of C and the formalization are untouched. See the [review response and verification](research/word-readability-2026-12-11/STATUS.md).

## Current TCS manuscript · 2026-12-11 (word-only evidence classification)

- A and B are the only main results. The [complete former English and Japanese sources and PDFs](archive/pre-word-only-2026-12-11/) preserve result C and its alias proof, the general shortening theorem and all removed preliminaries without edits.
- Sections 2–3 use only CFGs, finite word typings, and a self-contained binary reconstruction. The original A/B constructions remain; the upper proof applies directly to word representatives. Sharing suffixes of unary encodings still does not shrink the lower-bound witness.
- The introduction explains why an LG-only test cannot answer the fixed-vocabulary question, and gives a non-LG Brandt-cycle type whose period has more than one letter.
- An explicit coarse degree grows as the square of the logarithm of the semigroup size; the factorial exponent used for idempotent powers contributes to the typing-dependent constant, not the degree.
- Only the optional companion-operator transfer uses results of arXiv v5. Both editions built locally (EN 23 / JA 21 pages) and passed the alignment check. See [verification and handoff](research/word-only-2026-12-11/STATUS.md). No submission or external contact.

## Earlier milestones

The complete predecessor log is preserved [at the pinned pre-cut commit](https://github.com/growupkuriyama-hub/Papers/blob/3b0e1782cbe5c754e394b5e5c37b2898ae3adc89/11_sigma-grammar-quantitative-learning/PROGRESS.md); an exact copy is [stored with the archive](archive/pre-word-only-2026-12-11/PROGRESS.md). Its relative paths refer to the original directory.
