# Lemma 5.3 proof moved to an appendix (December 11, 2026)

Baseline: main faa3ec4.

- Section 5.1 now keeps the statement of Lemma 5.3 and a one-paragraph
  outline of its six claims. The full proof, unchanged except for the
  notation fixes below, is Appendix B (`typing-sentinels-proof-en.tex`,
  `japanese/sections/typing-sentinels-proof.tex`). Appendix order:
  A worked checks, B proof of Lemma 5.3, C degree bound. The Organization
  paragraph of the Introduction points to Appendix B.
- Remaining notation points:
  - Theorem 4.2 (and its uses in the Introduction, Lemma 5.1(i) and Appendix A):
    the two noncommuting names are now \(w_1,w_2\), so they no longer share
    the proof with the compared factors \(x,y\). Proposition 6.2 keeps its
    own \(x_1,x_2\).
  - Section 5.2: the generic block-reader buffer is \(b\), matching
    \(b_{\rm in},b_{\rm out}\); \(z\) is reserved for \(z=\Psi a^g\).
  - Claim 3 of Lemma 5.3: the code distance is \(\delta_{\mathrm c}\), distinct
    from the bound variable \(\delta'\) of Claim 2.
- Checks: `python3 -IWerror research/notation-collisions-2026-12-11/check_notation.py`
  (updated for the new file and the three renames) and
  `python3 -IWerror japanese/check_alignment.py` (pins refreshed; 37 labels,
  21 bibliography entries, 78 references, 21 displays) both pass.
  English 29 pages with the main text ending on page 21; Japanese 27 pages.
  No undefined references or box warnings in English; the Japanese build has
  one pre-existing underfull line in the Fleischer–Jack bibliography entry,
  also present at faa3ec4.
