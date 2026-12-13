# Paper13 pre-Astra stage 2 — status, 2026-12-13

Status: research-only work saved to branch. Base main dff2b1ee634c0a212b3230f5709038fcd89c91ac, a PDF refresh after the user-specified PR #481 merge commit 799ef1f5f235361b8a40a249338f6f4b5e16e4d4. Main and manuscript files unchanged by this work.

| Item | Class | Result | File |
|---|---|---|---|
| Independent audit §5/§7.3 | S | Existing N^8 tau³ and Gamma^15 reconstructed; no error affecting degrees found | AUDIT.md |
| Positive normalization | A1 | tau<=original rule thickness T, even with nullable NTs; hence g^9 T³ using old estimate | PROOF.md |
| Separate site length | A2 | N^6 tau³, cost g^7 T³ / Gamma^13 | SITE-SIZE.md |
| Typed antichains and minimum ideal | A3 | N^5 tau³, cost g^6 T³ / Gamma^12 | IDEAL-ANTICHAIN.md, PROOF.tex |
| Multihole counting | A4 | normal-image exponent K instead of 3K+1; frontier residue length O(HT) | MULTIHOLE.md |
| Green cancellation | A5 | r=2|S|+1 instead of 2^(3|S|-1)+2; J-depth descent | GREEN-CANCELLATION.md |
| Crossing | A6/C | Ω(Λ) fixed-N lower bound; one-sided record collision; quadratic lower unresolved | FAILED.md |
| General tests | A7 | accepting-run antichain threshold N²q²B(B+H0+Nτ+1)²; one-stage local-group special case | GENERAL-ANTICHAIN.md |
| Effective Boolean decision | S | marker insertion + regular intersection + nondeleting letter-equivalent CFG + effective Parikh; original Seki/VWJ checked | AUDIT.md |
| Remaining questions | B/C | linear crossing, arbitrary one-stage descent, polynomial number of multihole blocks, exact B.4 delay citation | OPEN.md, FAILED.md |

Degree table: in g+T, 12 using A1 alone with old main, 10 using A2, 9 using A3. In Gamma=|G|+tau_G+2, existing 15, A2 13, A3 12. These are different scales. Original main still states 15. The new representative is distribution-equivalent, not claimed to be a shortest actual typed yield. New work uses the current one-hole promise and F_s, no new assumptions for A3. Special cases separately marked.

Source coverage: both project indices and core English proof sections, selected Japanese sections/numbering, AUDIT §9, LEDGER, compression report, and targeted original passages from 07,12,03,14,02. Not a complete bilingual line-by-line or all-source review; not a proof audit of every theorem. No independent full build: local Git access failed in this environment, though GitHub connector reads/writes worked. No Lean verification performed. Do not infer build success from CI or the base PDF refresh. No third-party PDFs published.

Files saved progressively as separate commits, then indexed. See HANDOFF.md for priorities. No PR opened; no main merge.