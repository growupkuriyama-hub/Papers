# Integration of the proof exploration (December 11, 2026)

Baseline: main eacee03. Source of the drafts:
[`../proof-exploration-2026-12-11/REPORT.md`](../proof-exploration-2026-12-11/REPORT.md)
(ChatGPT exploration, reviewed by Claude before integration).

All eleven recommended drafts are adopted in both editions, including the
strengthenings No. 9 (characteristic samples with at most
\(N_{\widehat s}^{\rm init}+R_{\widehat s}\) words) and No. 10 (noncommuting
certificates of length at most \(2|\mathsf S|\), now stated in Proposition 6.1).

- Lemma 5.3 (Appendix B) tracks the distribution period of \(a\) directly on
  positive exponents; the six-claim structure becomes four paragraphs.
  `typing-sentinel-scales-en.tex` and its Japanese counterpart are removed.
- Section 5.2 uses one block-reader product; the return to words uses the exit
  state (block buffer \(y\) or suffix progress), so \(X_y\) and \(\Delta'\) disappear.
- Section 5.3 replaces factorization forests by repeated prefix types: at most
  \(2|\mathsf S|+1\) pieces. Simon (1990) and Kufleitner (2008) are no longer
  cited and are removed from both bibliographies. A sentence now justifies that
  the repeated prefix type is outside.
- Proposition 5.4 uses the left action of the Rees group on a row.
- Theorem 4.2 and Lemma 4.1: inside/outside classification of cuts and the
  longest-common-prefix induction. The special case of Fine–Wilf is proved in
  line and still credited to Fine and Wilf.
- Proposition 6.2: block-collision argument; Theorem 5.2: reorganized
  equivalences and completion.
- Degree: one product gives \(\Gamma_0=O(\Gamma^3)\), so the evidence bound is
  \(O(\Gamma^{3d_s+4})\) (previously \(4d_s+4\)); Appendix C updated.

Checks: `check_notation.py` updated (new requirements, retired \(\mathsf S_0\),
\(X_y\), \(\Delta'\), \(\varepsilon_\xi\), \(y_m\)); `japanese/check_alignment.py` pins
refreshed (37 labels, 19 bibliography entries, 71 references, 18 displays).
English 26 pages (the last page holds only the end of the bibliography and the
declarations), Japanese 24 pages. No undefined references or box warnings in
English; Japanese keeps its one pre-existing underfull bibliography line.
