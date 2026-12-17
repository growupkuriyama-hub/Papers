# Notation collision audit

Baseline: current main 7fc88865 (both R1 and R2 revisions present);
the supplied collision table was prepared against 03cb293. Apply its
A/B replacements by mathematical role, not by the old line numbers.

- Sections 1–3: \(D\) is data, \(\mathcal F\) a characteristic sample and \(K\) the minimal ideal.
  Contexts are \((u,v)\); compared factors are \(x,y\); \(p,q\) are types and
  \(\Pi\) is a set of types. Use \(\widetilde X,\omega_{\widetilde X},\chi_{\widetilde X}\),
  \(\varphi\), \(N_{\widehat s},R_{\widehat s}\), and \(\tau_*\).
  Name the fresh identity \(\mathbf{1}_{\sharp}\) at its definition.
- Section 4 and Appendix A: use logical \(\mathtt l\), names \(x_1,x_2\),
  block length/offset \(\kappa,\kappa_0\), interval endpoints/residues
  \(\pi_1,\pi_2,\alpha_1,\alpha_2\), and Iverson brackets for the cut formula.
  The two code grammars use \(Y_i,Y_i^-\), leaving \(U_1\) for the semilattice.
  In the post-R1 parser, use the run map and \(Z_{\rm in},Z_{\rm out}\).
  The numbered example still gives 187 and 640.
- Section 5 and Appendix B: use \(\Psi\) for the sentinel, \(\delta_0,\gamma,\rho\)
  for minimum distance, gcd and period, \(\nu,\nu_0\) for the pure yield
  length and threshold, and the \(\tau\) family for bounds. Use the existing
  legal choice \(|\mathsf S|!\) for the common subgroup exponent.
  The shortening lemma retains an arbitrary threshold \(q_{\mathsf S}\);
  its aligned-block application uses \(|\mathsf S|+1\).
  Rename the selected-code count, total value, common sentence length
  and degree estimates consistently with Appendix B.
  The slice block length is \(\Delta\), with \(\Delta'\) for the block reader
  that also handles the suffix split. Literal ends and buffers are distinct.
  The minimal-ideal proof uses \(k\) for elements of \(K\), \(h\) for group
  coordinates and \(y_m\) for the gap word; its image is written explicitly in products.
- Sections 6–7: use \(k_*\) for the product of the table elements, write
  \(|v_e|\) rather than \(d_e\), and distinguish \(\mathsf S^1\) from
  \(\mathsf S^\sharp\). The post-R2 automaton state set is \(\mathcal Q\)
  (leaving \(Q\) for the acceptance modulus); the auxiliary semigroup is
  \(\mathsf S_0\). The NL-completeness proof and the transfer result are unchanged.
- Retain the standard Rees sandwich matrix \(P\), results A/B, the two
  reconstruction names, and independently bound indices where their roles
  are evident. README now identifies Theorems 4.2 and 5.2 and does not pin
  stale page counts. No edits to formalization or historical archives.

Verification: `python3 -IWerror research/notation-collisions-2026-12-11/check_notation.py`
checks the scoped math identifiers in both editions and exhausts the half-open
cuts in the length-640 example. Bilingual alignment: 36 labels, 21 bibliography
entries, 72 references, 21 displays. English 29 pages; Japanese 27 pages.
Both were rebuilt without final TeX warnings, undefined references or box issues.
