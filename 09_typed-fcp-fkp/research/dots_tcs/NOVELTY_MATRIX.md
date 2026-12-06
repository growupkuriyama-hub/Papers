# Novelty audit (preliminary)

Paper 01: fixed-typing positive-data identification; its theorem and doubled-word phenomenon are excluded as flagship novelty. Existing 09: capture and deletion bounds; restored algorithm-specific data lower bounds; three quantitative additions awaiting proof audit. Paper 02/03/06/07/08: overlap not yet verified. Paper 10: tree-grammar observer complexity; avoid replacing string evidence with tree/DAG complexity as the central result. External comparison priorities: Clark–Eyraud–Habrard 2010 §7.2; Kanazawa–Yoshinaka 2017; Yoshinaka 2011/2012/2015; Leiß 2014; all UNREAD for this run. The finite-stop two-target claim is a comparison baseline, not flagship novelty.

| Result | Assumptions and conclusion | Relation to #1 and prior work |
|---|---|---|
| QDL-REC and QDL-PRIMAL | M_n; estimates for specified reconstructors from known capture | 09 refinements; not independent flagged novelty |
| QDL-STOP | Two-target finite terminating identification | Standard transcript argument; not a novel learning result |
| P2-REC-NOGO | Fixed typing, polynomial CFG; polynomial witness cardinality | Direct consequence of #1's witness construction, not new |
| P1-ONE-RESET | Exact untyped KY2017 Algorithm 1; seed and global bound B on word length; favorable polynomial stabilization | Independent of all #1 results. Quantified version of candidate freezing with an explicit two-pool argument; compare 2011/12 and survey before asserting novelty. |
| P2-SEMANTIC | Same learner, rank 1 and single contexts, fixed alphabet, linear words; ≥2^n robust positive witness and post-reset workload | Independent construction; distinct refutable initial labels each induce genuine false positives, not #1 deletion. No claim against all learners. External priority unverified. |
| P1-BASIS | Two-sided congruence on factors; q positive carriers suffice for all tests | Standard congruence substitution used as a structural sufficient condition, not claimed new in isolation. |

| R2-FOLD | Same original positives/MQs, same CFG outputs; exponential separation in order-independent witness cardinality | Independent of #1 and existing long-word families. Regular live-state cover (Angluin) and linear regular control (Takada) are prior; candidate novelty is the quantitative comparison and explicit shared family. |
| R2-SPARSE | At most four positives in addition to each proposed inadequate witness | Removes exponential preamble from witness counterexample, not simultaneous large reset workload. |
| R2-PERSIST | Original KY2021 m=1, guarded EXREG KY2023, and explicitly configured Yoshinaka 2015 rank-one string variant | A subject-specific lower transfer versus their qualitative convergence and per-stage polynomial claims; no broader priority assertion. |

| R2-RANDOM | Same learner inputs; arbitrary witness separation 4 vs 2^n, random folded success with O(log(1/δ)) distinct positives, and high-probability Dual post-reset backlog 2^((1−η)n) | No use of Paper #1 or its metrics. Upper combines classical live cover with four high-mass carrier groups; lower uses independent activation and test-carrier priorities. The random-order separation is a priority-check target, not a claim that random-order grammar inference itself is new. |

- R3-Y2011 CHECKED-LOCAL. Audited the supplied primary source, printed pp. 429–440. Lemma 7 already proves fixed-pool all-bad-rule refutation counting; §5 already draws the residual analogy. The binary-CNF Algorithm 2 is not KY2017's rank-one terminal-block learner. No direct implication for the matched-access or post-reset separation was found.

- R3-RESET-LAG CHECKED-LOCAL and CHECKED-FINITE. Found an exact Algorithm 1 counterexample to the per-stage consistency assertion used in the wording of KY2017 Theorem 3: L={a,aaa}, inputs a then aaa. The unchanged algorithm can lack a strict order-independent correctness witness even for finite rank-one strong singleton-context languages. Eventual identification is repaired by the next-round guard, not invalidated.

- R3-LIT-DFA. Audited García–López–Vázquez de Parga (TCS 2012) author manuscript, especially definitions and Theorem 3. It distinguishes data-dependent promotion/merge order in a labeled-data DFA algorithm, not arbitrary positive arrival order in an online CFG learner. Corrected the canonical mask example to assert one-stage equality only; permanence is not shown by it.

- R4-LIT-SGL. Rechecked Clark–Eyraud 2007 JMLR §§2,4.2 and Theorems 9, 12, 15; distinguish their batch positive-only supersample guarantee from ours. Checked an author-uploaded de la Higuera manuscript section on polynomial characterization; 1996 promotion/merge chapter metadata verified only, cannot claim its proofs inspected. Began editing the compact core from pinned R3 source.

- R4-SYNC. New stand-alone 19-page English TCS research draft built, visually spot-checked and synchronized. Includes cooperative higher-rank refutation, finite-trace verification, dense resets, fixed-error setting, and robustness to natural modifications including unit-free fixed start. Finite dense and unit-free parser checks recorded. Not submitted; independent mathematical and complete priority audit remain.

- R4-RELATED-Q. Reviewed primary positive+MQ papers Tajima et al. 2004 (TCS, Def. 3, Thms. 6,19,20) and Sakamoto 1995 publisher abstract plus author's 1998 thesis §§3.1–3.2; these already give rule-exposure representative samples and fixed-sample query upper bounds. No corresponding reset-sensitive matched lower bound found. Rossmanith 1999 and Mansouri et al. 2026 abstracts checked, not their full theorems.

- R4-SYNC-CITED. Integrated the closest primary citations (Sakamoto, Tajima et al., Rossmanith) and distinguished necessary carrier groups from specific indispensable identities. Verified synchronized 19-page source/PDF and exact finite logs. Working verdict REVISE, strong merits as a TCS candidate but not ready for unreviewed submission.

## R5 independence and optimization comparison

| Primary source | Checked range | Difference from 09 |
|---|---|---|
| Karp 1972 | problem 17 p.96; reduction pp.99–100 | Source 3DM only; not grammatical inference, no candidate pools. |
| Kirkpatrick–Simon–Zilles 2019 | author PDF pp.1–4, ordinary TD definition and no-clash introduction | Class-wide choosing samples/alternate concept consistency vs. one literal Dual target and all histories; matching complexity independently credited. |
| TCS #1 arXiv:1409.6247v5 | §§2–3, Thm 3.4, §6 Prop 6.4 | Fixed supplied typing and prolonged/long witnesses vs. raw short-word protocol-specific matched-access separation and offline instance optimization. |
| arXiv:2609.34560v1 | §3.4, Apps. A, D and E (selected results) | Typed connectivity/spanning-tree/connected witness cover vs. literal Dual edge cover and reachable output basis; no required observer. |
| Paper 10 current main on GitHub | top-level theorem map and abstract/intro | Tree/algebra observer, class-wide learning and tree node counts vs. raw string protocol and offline complexity. |

See [full audit](literature/R5-related-and-independence.md). No literature search proves worldwide priority. Exact submitted #1 revision not verified here; the full 1996/1999 sources were subsequently consulted and cited.

## Overnight R5N
Karp 1972 (definition of CNF satisfiability and Theorem 2 attributed to Cook) is the primary source for the source problem, not for the literal role or failure characterization. The reduction uses no tree/typing result. Width threshold measures how many contexts a single candidate label may conjoin, while queries, rank, positive text and semantic exactness are unchanged.

## R5D 
Stockmeyer (1976) official publisher record checked for hierarchy background. The source complement-CNF problem follows directly by applying a gate CNF to the negated deterministic predicate, with auxiliary variables in the inner counterexample block. This classical characterization is not proposed as new. The paper's result is that the literal full-alphabet role hypothesis, reachable marker order, and weighted *choice* of positive witness instantiate both quantifier levels with exact language output. No supplied finite-typing machinery or long deletion words are used.

## R5G: width-sensitive approximation

Locally verified: binary-weight minimum evidence is Sigma_2^P-hard to approximate within N^(1-epsilon) at every fixed width >=2 and fixed rank >=1 on length-two targets over growing indexed alphabets. A bounded-strength covering array compresses poison incidences; the gap transfers from the primary Succinct Set Cover result. Width one with a compulsory supplied marker has a weighted 11/6 greedy approximation: each item covers at most two letter requirements and one minimal predecessor class. Neither result settles unit-weight second-level completeness, fixed-alphabet exact verification hardness, or marker-free width one. See `proofs/R5G-approximation.md`, `proofs/R5G-width-one-approx.md` and `experiments/r5g-array-gap-check.log` for the proof, scope, and tests.
