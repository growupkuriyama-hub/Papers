# Stage 6 — status (2026-12-15)

Pinned base main: 02294160899a05c2096d2d9817d0bc6a46da8370.
Branch: 13/stage6-gpt-exploration. Research only. No manuscript or Lean changes.

- STAGE6-RESEARCH.ja.md (commit d47333bf6ab7cf7110f646ede7f30e6ce5f6c6d4): four requested PILOT claims independently proved; D1 two-site descent or site count, D2 direct local-period induction, D3 disjoint descents and path-density bound; monogenic live quotient structure; actual CFG counterexample to gap commutation; source checks.
- LOCAL-MONOID.ja.md (commit ea1b2604929ff61199b1a19d53eb16efcb8f7f27): L1 local monoid under diagonal F_s; L2 heterogeneous short edits reaching K; L3 alternative C.1 without factorial or idempotent batch.
- All new proofs are handwritten mathematics, not Lean-checked and not independently audited by a third party. Existing Sites, Exchange, Crossing, decomposition and associated hypotheses are retained dependencies.
- Local period bound preserved; diagonal representative exponent and cost exponent 8 preserved in candidate proof. No claim of whole-paper reverification or new classification.
- ZIP-specific notes unavailable. Six preparation files obtained directly from GitHub; pinned main.tex, period.tex, degree.tex, growth.tex, completion.tex consulted. Reader 04/17/19 selected passages checked. No private PDF copied to GitHub.
- Open: common suffix/distribution uniformity for heterogeneous K-type descents; full replacement of Crossing/Sites/Exchange; independent direct representative-length proof; additional literature audit.
- Next Astra: first give old BLIND-START alone; afterward compare with the above two notes. No automatic integration into main. Review-burden estimate 137 remains the baseline until an independently checked adoption candidate is compared.

## Round 2 (2026-12-15)

Research start branch head: 87a2ff614f9676ad4641e02069eabb5a9ef67b90; main as above.

- ROUND2-AUDIT.ja.md (bf17b1ac2ca0509a21d8e2a8c66f6db047f37855): A1–A5, D1–D3, L1–L3 re-audited; no principal claim rejected; D3 terminology corrected; D1 separate actual/display budgets.
- ROUND2-RESEARCH.ja.md (9e8936b222a143d4fda7cc4cfc20dba629da230e): R1 lattice alignment using a commuting reference, R2 two budgets, R3 local short commuting K anchor, R4 alternative diagonal estimate O_s(N^4 tau^3), preserving evidence degree 8. Heterogeneous-site uniformity is solved conditionally and the sufficient conditions are obtained in the diagonal proof. Not a full removal of Sites/Exchange/Crossing.
- ROUND2-COUNTEREXAMPLES.ja.md (bcb9343f0e65699e9a9a4960a17dda8551156203): actual CFG counterexamples to unconditional common-suffix claims; typed residual partial transformation representation.
- ROUND2-LITERATURE.ja.md (2ff90f79fcc37bbccdfc905c95973a1f40b32dd9): exact source locations for selected Reader 04/05/17/19; variable-length marked rectangle reformulation, NTS/CC separation example, conditional congruence presentation.
- ROUND2-HANDOFF.ja.md (a0c7297fed900c92f251a0cf8dca7f00bee94687): priority open problems and suggested verification split.

All Round 2 results are handwritten proofs or explicitly identified conditional/negative results. No Lean checks, no paper-wide revalidation, no manuscript edits, and no quantitative review-burden re-estimate. ZIP unavailable. Next: eliminate local same-label Sites from R3, or find an independent short-anchor mechanism for general rank descent; compare alternative C.1 proof sizes before adoption.

End-of-session main observed: 9159c249855ede270a728d0c31eb7aaa4eb73e9c. Concurrent advancement, not made by this research session. Compared Git blob SHA of main.tex, period.tex, degree.tex, learning.tex, classification.tex against pinned main; all five identical. No claim about other files. Research remains pinned to the starting main.

## Round 3 (2026-12-15)

Research start main: 9159c249855ede270a728d0c31eb7aaa4eb73e9c.
Research start branch: 6c305cc4a496e001dcf533fb788caefa6bb86d00.
Seven target TeX blobs identical to 02294160899a05c2096d2d9817d0bc6a46da8370.

- ROUND3-AUDIT.ja.md (a3706c32ac520146fddae8f6dc1365885b3c66b1): R1–R4 re-audit; no rejection.
- ROUND3-RESEARCH.ja.md (14220951e5b91fea35a2a4d6df182c186c5e7e86): T1–T4, local units and additive first-rank descent; O_{s,A}(NP²) for minimal-rank e and O_{s,A}(N^{2ell−1}P^{2ell}) in combination with later D2 stages. Still uses Crossing, later stages still use Sites/Exchange/Returns.
- ROUND3-WIDTH.ja.md (a6ff58c2b5b71fb3d5587a9789cb5bf9c32331fd): finite reachable-state proof of Width, bound (|T|+1)2^{|T|}, exact abstract edit-robustness characterization.
- ROUND3-DIRECT-DECOMPOSITION.ja.md (2bb99e6c62a1686c74cc1a4872f2f95f8208ed5e): E1–E3 directly derive periodic decomposition from state returns and F_C. Highest-priority adoption candidate: replace both Width and One decomposition by one lemma; no factorization forest, no extra N/tau/m factors.
- ROUND3-DECOMPOSITION-CANDIDATE.tex (9e2fa99ba8f0fe22c5b1ef442804e1901048bb6f): research-only proposed English TeX fragment. Not applied or compiled.
- ROUND3-COUNTEREXAMPLES.ja.md (d1e8cd0357984f4e5f5dcf024e5d588ada7b29cd): typed partial-action obstruction to short relative returns; finite tests passed for all labelled semigroups with ≤3 elements.
- ROUND3-LITERATURE.ja.md (df3bb5909a0e147990147155ada495eb728521fb): primary Reader 07/14 checks; forest citation removal candidate.
- ROUND3-PROOF-COMPARISON.ja.md (9afe7786ea8d951595722bff40ee1a7bcbb43013): compare existing and three research routes; recommend E2 first.
- ROUND3-HANDOFF.ja.md (7bc7fc1c8a1634514e24d2706af3e321f63c4fa8): open problems and adoption order.
- round3_check.py (5db67afb9970e903a60d09dd537d05c9919a6e94): reproducible finite tests, not Lean.

No manuscript changes, no Lean changes, no other-paper changes, no paper-wide verification. No third-party PDF uploaded. ZIP not mounted. All new general proofs require independent audit before adoption. The full heterogeneous lower-rank anchor and removal of Crossing remain open. Review-burden numerical estimate not updated.
