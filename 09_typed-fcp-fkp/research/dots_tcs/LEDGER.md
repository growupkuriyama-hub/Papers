# Claim ledger

| ID | Status | Evidence / dependencies |
|---|---|---|
| QDL-REC | CHECKED-LOCAL | Base main.tex cor:qdl-rec-profile; depends on lem:rec-kernel and thm:deletion. |
| QDL-PRIMAL | CHECKED-LOCAL | Base main.tex cor:qdl-primal-profile; depends on cor:primal-data and the specified learner. |
| QDL-STOP | CHECKED-LOCAL | Base main.tex prop:qdl-terminating; finite stopping, not limit identification. |
| P1 | OPEN | Independent transfer from short presentations to bounded exposure/refutation. |
| P2 | OPEN | Fixed alphabet, polynomial word length and exponential number of evidence items. |
| P3 | OPEN | Protocol separation with equal access. |

CHECKED-LOCAL means proof of the addition checked relative to base lemmas; no independent source/theorem audit. See [S0 audit](reviews/S0-base-additions.md).

| P2-REC-NOGO | KNOWN-CONSEQUENCE | [Paper 01 witness count](attempts/P2-rec-nogo.md); rules + symbols, independent of word lengths. |

| LIT-CEH10 | CHECKED-LOCAL | [Original source comparison](literature/CEH2010.md): §7.2 states an exponential DFA kernel remark but gives no proof or word-length restriction there. |

| LIT-KY17 | CHECKED-LOCAL | [Algorithm and theorem comparison](literature/KY2017.md); primal reset transcription needs verification. |

| P1-ONE-RESET | CHECKED-LOCAL | [Favorable-order transfer](attempts/P1-one-reset-transfer.md). Quantifies over one positive order; independent of typing. Needs adversarial audit and novelty comparison. |
| P2-DUAL-NOGO | PROOF-DRAFT | Corollary of the same draft: short global word bound + small bounded-width context SPP gives short favorable text. |

| P1-P2-ROBUST | PROOF-DRAFT | [Short-word upper/lower separation](attempts/P1-P2-two-sides.md). Exponential robust witness vs polynomial best order for standard dual; syntactic scope only. |

| P2-SEMANTIC | CHECKED-LOCAL | [Semantic counterexample](attempts/P2-semantic-upgrade.md): good-rule derivability turns each surviving bad initial label into a false positive. |

| P2-CHECK | CHECKED-FINITE | [Exhaustive n=2..8 local predicates](experiments/p2-short-check.md), no full-learner simulation. |

| P1-BASIS | CHECKED-LOCAL | [Congruence basis](proofs/P1-robust-soundness-basis.md); universal exact rule testing after q carriers, no general immediate completeness. |

| DRAFT-INSERT | CHECKED-LOCAL | main.tex sec:qdl-orders contains checked favorable transfer and semantic separation; no external priority or build claim. |

| LIT-Y2012 | CHECKED-LOCAL | [Primary-source comparison](literature/Yoshinaka2012.md): fixed-pool finite refutation and exposure seed are prior art; reattributed. |
| P3-FIXED-START | NO-GO | [Unit-rule simulation](attempts/P3-fixed-start-no-go.md): restricting to one start with the same test does not solve semantic lower family. |

| BUILD-2026-12-05 | VERIFIED-BUILD | [Build report](reviews/build-2026-12-05.md); final TeX matched remote blob; 33-page English PDF. |

| A-FOLD | PROOF-DRAFT | [Fixed encoding + live-state tables](attempts/A-folded-observation-tables.md); protocol separation, not a novelty claim for DFA tables. |
| C-SPARSE | PROOF-DRAFT | [Sparse activations and fixed-pool barrier](attempts/C-sparse-activations.md); distinguishes witness failures from simultaneous local workload. |

| A-FOLD-FULL | PROOF-DRAFT | [Full same-access proof](proofs/R2-A-matched-folded-learner.md). DFA O(n), robust O(n) positive witnesses, query/time explicitly batch-relative. |

| C-SPARSE-FULL | CHECKED-LOCAL | [Sparse activation](proofs/R2-C-sparse-and-recovery.md): counterexample extension adds at most 4 positive words. |
| C-RECOVERY | CHECKED-LOCAL | [Arbitrary-history recovery](proofs/R2-C-sparse-and-recovery.md): attainable correcting continuation polynomial in explicit history and seed, fixed r,k and bounded word length. |
| BD-SUPPORT | CHECKED-LOCAL | [Minimum correction criterion](proofs/R2-C-sparse-and-recovery.md): hit false derivation supports with rejected items; no effective general construction claimed. |

| LIT-T87 | PRIMARY-CHECK | [Takada precursor](literature/Takada1987.md); regular control-set reduction is known. |

| LIT-Y15 | PRIMARY-CHECK | [Original Algorithms 4/5 and Lemmas 9/10](literature/Yoshinaka2015.md); favorable strategy prior; 2015 fixed-start transfer candidate. |

| LIT-KY21 | PRIMARY-CHECK | [KY2021](literature/KY2021.md) Alg. 1 lower bound transfers for m=1 without denying its per-stage polynomial MQ estimate. |

| LIT-KY23 | PRIMARY-CHECK / LOWER TRANSFER | [KY2023](literature/KY2023.md) Alg. 1 retains mandatory atom-only path with a unique failing operand in its start unit rule. |

| R2-TEX | CHECKED-LOCAL | Main source thm:qdl-matched-fold / lem:qdl-live-cover and sparse activation, semantic proof checked; external priority open. |

| R2-A-CHECK | CHECKED-FINITE | [Exact DFA product checks n=2–8](experiments/r2-folded-check.md); two tested batches each, all encoded strings within each product. |

| R2-A-TABLE | CHECKED-LOCAL | [Small experiment set](proofs/R2-A01-small-experiment-set.md); at most q additional columns across the whole stream, polynomial MQ count in actual positive volume. |

| R2-C-RANDOM | PROOF-DRAFT | [Random-order remaining workload](proofs/R2-C-random-order.md): conditional binomial at the forced reset, 3-element sparse activations. |

| R2-A-C-FOUR | PROOF-DRAFT | [Four carrier groups and random matched-access separation](proofs/R2-A-C-four-carrier-cover.md). No target language known to the learner; witnesses used only in proof. |

| R2-RANDOM-TEX | CHECKED-LOCAL | Main thm:qdl-matched-fold and prop:qdl-random-fold; four-carrier cover and binomial backlog arguments scrutinized. |

| R2-FOUR-EXP | CHECKED-FINITE | [Four-word live cover and DFA equivalence tests](experiments/r2-four-cover-check.md) n=2–8. |

| R2-BUILD | VERIFIED-BUILD | [38-page source/PDF compilation and hash audit](reviews/build-r2.md). |

| R3-NEAR-UNIFORM | PROOF-DRAFT | [Poissonized near-uniform extension](proofs/R3-near-uniform-draws.md); not in PDF, no claim for arbitrary marginals. |

- R3-RESTART. Confirmed nominated R2 HEAD and received both Round 3 attachments. Proceeding with the 2011 primary-source audit; do not redistribute the PDF.

- R3-Y2011 CHECKED-LOCAL. Audited the supplied primary source, printed pp. 429–440. Lemma 7 already proves fixed-pool all-bad-rule refutation counting; §5 already draws the residual analogy. The binary-CNF Algorithm 2 is not KY2017's rank-one terminal-block learner. No direct implication for the matched-access or post-reset separation was found.

- R3-A-TRANSVERSAL CHECKED-LOCAL. Exact semantic soundness-witness characterization for the moving rank-one Dual pool in presence of a compulsory fresh-symbol trigger. It uses activation-compatible blocker hyperedges for entire false derivations; fixed-pool rule counting does not give the reverse implication. Completeness remains separate.

- R3-RESET-LAG CHECKED-LOCAL and CHECKED-FINITE. Found an exact Algorithm 1 counterexample to the per-stage consistency assertion used in the wording of KY2017 Theorem 3: L={a,aaa}, inputs a then aaa. The unchanged algorithm can lack a strict order-independent correctness witness even for finite rank-one strong singleton-context languages. Eventual identification is repaired by the next-round guard, not invalidated.

- R3-C-PERSISTENCE CHECKED-LOCAL. Under the same uniform random permutation, the semantic errors from reset-exposed gates alone prevent permanent Dual correctness until at least 8*2^n minus O_p(2^(n/2)) distinct words, with an explicit mixed survival limit. Independently checked the near-uniform Poisson lower bound; it does not assume a small elapsed time at d.

- R3-TEX. English main.tex integrates the one-update-lag correction and nonvacuous grace witness, rank-one soundness transversal, late persistence, and near-uniform IID/weighted permutations. The prior R2 PDF is deliberately untouched at this source checkpoint.

- R3-PDF. Built and synchronized the 40-page English PDF with the R3 TeX. Source blob 1a27090922f488d6b9b4ac25bc04e86ce3822604; PDF blob 73687c83265b26513c931db1a03ee58f6daf3e11. REVISE; original-source priority review and adversarial recheck remain open.

- R3-DUAL-EXPERIMENT CHECKED-FINITE. Literal rank-one KY2017 candidate generation, finite-factor pruning, old-grammar reset guard, and exact single-word recognizer reproduce the lag example and all 4+8 sparse gates for n=2,3. A rank-two genuine candidate has a split refutation surviving either carrier alone but failing when both are observed.

- R3-B-PATH-WIDTH CHECKED-LOCAL. The minimum live-state-cover size for any regular code equals width of the live-SCC reachability poset (all lengths unrestricted), giving a representation-dependent witness upper bound. It is exact for raw-table equality, not in general after decoding: a canonical-domain mask can make a fewer-state erroneous code hypothesis exactly right on decoded inputs.

- R3-LIT-DFA. Audited García–López–Vázquez de Parga (TCS 2012) author manuscript, especially definitions and Theorem 3. It distinguishes data-dependent promotion/merge order in a labeled-data DFA algorithm, not arbitrary positive arrival order in an online CFG learner. Corrected the canonical mask example to assert one-stage equality only; permanence is not shown by it.

- R3-C-MULTI-RESET DRAFT. Replaced the unique trigger word by R=2^floor(alpha*n) interchangeable triggers for any fixed 0<alpha<1/2. A new dense branch independently exposes their folded residual chain, so the folded learner waits for no trigger. The first trigger appears at sublinear rank while the actual Dual gate errors still persist to within O_p(R*sqrt(2^n)) of exhaustion.

- R3-MULTI-EXPERIMENT CHECKED-FINITE, theorem CHECKED-LOCAL after separate symbolic check of D_i quotients, folded phase coverage, and compact-truncation limit. At alpha=0.4, eight deterministic five-group batches at each n=2..8 passed minimal trie residual coverage and exact encoded DFA-product equivalence with no trigger example.

- R3-TEX-MULTI. English main.tex now includes the many-trigger extension and the live-SCC cover-width lemma. Replaced the inaccurate label set-driven by online for the cached experiment procedure. PDF at previous source until rebuild.

- R3-SYNC. English 42-page manuscript and PDF match. Includes the nonvacuity correction, moving-pool transversal, uniform and near-uniform bounds, exponential family of interchangeable triggers, and live-cover width. REVISE: TCS positioning and independent nearest-work audit still required.

- R3-C-ONE-ACTIVATOR DRAFT. An inserted separator inside each mirrored suffix can make a single explicit positive expose both the relevant context and terminal template; this plausibly moves the multi-trigger threshold from R=o(sqrt(N)) to R=o(N). Grammar and finite-learner gate derived; the folded residual enumeration and concentration are marked for separate verification.

- R3-C-ONE-ACTIVATOR CHECKED-LOCAL. The seven-word cover proof works, including the shared first matching column and the two finite-memory states over each lagged-mirror phase. This gives exponentially many interchangeable triggers for any exponent alpha<1, with rigorous end-of-sample tail. Separate draft proof not yet in synchronized PDF.

- R3-EXPERIMENT-CLOSE. Single-activator proof passed exact folded DFA product on eight covers for each n=2..8; the literal Dual parser reproduced every sparse gate at n=2,3. Added a new DRAFT design for a constant-mass trigger: distinguish one necessary informative carrier from exponentially many randomly arriving positives while waiting for it. English 42-page PDF remains synchronized and contains results through the earlier many-trigger theorem.

- R4-A-DENSE CHECKED-LOCAL. Trimmed the constant-mass candidate to five disjoint branch types. Proved rank-one strong singleton contexts, four-word raw live cover, half-mass reset and Beta(1,2) obstruction rank law. The obstruction persists for every o(M) prefix length w.h.p., but requires only one informative correcting carrier, not exponentially many. Source/PDF unchanged.

- R4-B-COOPERATIVE CHECKED-LOCAL. Derived an exact activation-compatible bundle theorem at every fixed rank and a marker-free exact semantic (both soundness and completeness) criterion from reachable bad transitions. At most one state-changing repeat per observation set gives polynomial counterexample traces for explicitly listed finite targets: verifier in coNP, minimum-witness decision in Sigma_2^P (upper bounds only). Corrected dense-family exact maximum length to 3n+4.

- R4-LIT-SGL. Rechecked Clark–Eyraud 2007 JMLR §§2,4.2 and Theorems 9, 12, 15; distinguish their batch positive-only supersample guarantee from ours. Checked an author-uploaded de la Higuera manuscript section on polynomial characterization; 1996 promotion/merge chapter metadata verified only, cannot claim its proofs inspected. Began editing the compact core from pinned R3 source.

- R4-CORE-TEX. Replaced the mixed legacy draft with a stand-alone quantitative-learning manuscript. Exact protocol and lag, cooperative/marker-free criteria, same-access short-word separation, uniform/weighted/dense-reset theorems, costs, prior work, and limitations now form the core. Legacy presentation/deletion theories remain pinned at f63a87fe742f7d1dc552b4fabe6b93cb4884b63a. PDF temporarily previous; build pending.

- R4-D-ERROR CHECKED-LOCAL. Under a specified balanced labeled evaluation distribution on F_n and the barred negatives, standard Dual incurs a fixed error throughout a macroscopic random training interval with probability 1/4-o(1); Folded is already exact. No claim about errors under positive-only evaluation or PAC learning. Also fixed the build environment after a stale IJFCS auxiliary file contaminated the new article class.

- R4-C-ROBUSTNESS CHECKED-LOCAL. The semantic lower bounds survive an immediate consistency repair and restricting the start to the empty context, provided empty-block unit rules survive. Under rank-two with unit bans an epsilon sibling still simulates the gate. Rank-one unit ban plus fixed start eliminates this particular proof, not proved polynomial.

- R4-C-UNITFREE CHECKED-LOCAL. Stronger than the previously stated limitation: a one-letter terminal prefix t in a modified family transfers the gap to the fixed-start, rank-one, unit-free Dual (also with eager lag repair). Added a dense t branch so the prefix is exposed by d w.h.p. and the five-word folded upper remains constant under uniform order.

- R4-A-EXPERIMENT CHECKED-FINITE. Eight deterministic four-word batches for each n=2..8 passed exact folded product equivalence and minimized-trie live cover. Literal rank-one parser reproduced all 4+8 dense-reset activation/retention probes at n=2,3. These are finite checks with full small candidate pools, not all-history claims.

- R4-CORE-FINAL-TEX. Integrates balanced test-distribution error, fixed-start and unit-free robustness, all cost scales and tightness of the Dual robust evidence bound on F_n. PDF synchronization pending build pass.

- R4-SYNC. New stand-alone 19-page English TCS research draft built, visually spot-checked and synchronized. Includes cooperative higher-rank refutation, finite-trace verification, dense resets, fixed-error setting, and robustness to natural modifications including unit-free fixed start. Finite dense and unit-free parser checks recorded. Not submitted; independent mathematical and complete priority audit remain.

- R4-RELATED-Q. Reviewed primary positive+MQ papers Tajima et al. 2004 (TCS, Def. 3, Thms. 6,19,20) and Sakamoto 1995 publisher abstract plus author's 1998 thesis §§3.1–3.2; these already give rule-exposure representative samples and fixed-sample query upper bounds. No corresponding reset-sensitive matched lower bound found. Rossmanith 1999 and Mansouri et al. 2026 abstracts checked, not their full theorems.

- R4-SYNC-CITED. Integrated the closest primary citations (Sakamoto, Tajima et al., Rossmanith) and distinguished necessary carrier groups from specific indispensable identities. Verified synchronized 19-page source/PDF and exact finite logs. Working verdict REVISE, strong merits as a TCS candidate but not ready for unreviewed submission.

## R5 claim states
| Claim | State | Scope |
|---|---|---|
| R5-WEIGHTED-PRODUCT | CHECKED-LOCAL, CHECKED-FINITE | Complete marked position products, true literal induced alphabet product, weighted NP-complete at length three; superseded as lead by unit weights. |
| R5-LINEAR-EXPOSURE | CHECKED-LOCAL, CHECKED-FINITE | Rank/width one, three disjoint positional alphabets, linear hypergraph; every output induced on observed vertices. |
| R5-FIXED-CODE | CHECKED-LOCAL; interval tests CHECKED-FINITE | Raw six-letter periodic code, length O(log corpus cardinality), sound arbitrary cuts and no unseen token. Full encoded CFG not exhaustively enumerated. |
| R5-MIN-HARD | CHECKED-LOCAL | Unweighted restricted NP-complete, general NP-hard; all finite grace. Affine exact cover reduction. |
| R5-ROLES | CHECKED-LOCAL, CHECKED-FINITE | Any length-two target, width/rank one; FPT in alphabet size; marked exact P with minimal predecessor-class basis. |
| R5-TRUNCATED-ACTIVATION | CHECKED-LOCAL | Homogeneous length ell, width one, any r; (r+1)(2ell−1) carriers expose unsoundness; marked soundness P for fixed r and ell. |
| R5-SATURATED-EXACT | REFUTED | Universal testing of saturated supersamples does not guarantee exactness in reachable stale pools, even a compulsory marker and length two. |
| R5-EDGE-DOM | WITHDRAWN | Stale pooling invalidates the naive edge domination reduction. |
| R5-VFY-LOWER / R5-SIGMA2-LOWER | OPEN | General exact verifier coNP-hardness and minimization Sigma_2-hardness not established. |
| R5-MANUSCRIPT | AUTHOR-REVIEW-PENDING | Synchronized final build for author proof review, not approved or submitted. |

## Overnight R5N
| Claim | State | Scope |
|---|---|---|
| R5N-LENGTH2-RANK-WIDTH | CHECKED-LOCAL; small cases CHECKED-FINITE | Full role formula for all fixed positive ranks/widths; width one and marker in W yields P. |
| R5N-VERIFY | CHECKED-LOCAL, CHECKED-FINITE examples | Exact ROBUST-VERIFY coNP-complete already on indexed-alphabet length-two targets with compulsory marker and W=L minus one word for fixed r>=1,k>=2 and finite grace. Supersedes the general verification-hardness OPEN label at these widths, not at width one. |
| R5N-WEIGHTED-MIN | CHECKED-LOCAL | coNP-hard at k>=2 by making excluded word unaffordable and upward closure. No second-level lower bound. |
| R5N-CODE-REPROOF | CHECKED-LOCAL | Width-one six-letter optimization rederived via parse-chain gap; explicit membership bound excludes padded code promises. |
| R5N-SELECTORS | DRAFT, not in manuscript | Conditional option semantics feasible; one-per-existential-variable quota and fixed-alphabet verifier coding remain open. |

## Daily R5D
| Claim | State | Scope |
|---|---|---|
| R5D-SELECTABLE | CHECKED-LOCAL; small cases CHECKED-FINITE | Full-alphabet baseline and conditional literal options; actual marker-last saturation plus arbitrary accepted repeats, and all unwanted omissions controlled. |
| R5D-WEIGHTED-MIN | CHECKED-LOCAL | Sigma_2^P-complete for fixed positive rank and fixed width >=2, all fixed finite grace, explicit length-two targets with indexed alphabets and three strictly positive polynomial weights. Supersedes R5N weighted lower alone and general weighted second-level OPEN at these widths. |
| R5D-UNIT-WEIGHT-EXTENSION | OPEN | No Sigma_2 lower bound proved for unit costs; prohibited target words cannot merely be assigned high weight. |
| R5D-RELEASE | AUTHOR-REVIEW-PENDING | 28-page English and PDF synchronized, independent local AI rederivations only, no submission. |

## R5G: width-sensitive approximation

Locally verified: binary-weight minimum evidence is Sigma_2^P-hard to approximate within N^(1-epsilon) at every fixed width >=2 and fixed rank >=1 on length-two targets over growing indexed alphabets. A bounded-strength covering array compresses poison incidences; the gap transfers from the primary Succinct Set Cover result. Width one with a compulsory supplied marker has a weighted 11/6 greedy approximation: each item covers at most two letter requirements and one minimal predecessor class. Neither result settles unit-weight second-level completeness, fixed-alphabet exact verification hardness, or marker-free width one. See `proofs/R5G-approximation.md`, `proofs/R5G-width-one-approx.md` and `experiments/r5g-array-gap-check.log` for the proof, scope, and tests.

## R5H — Reachability and the marker-free boundary

The length-two output depends only on pooled role sets. A reset-time state graph with at most 4^|Sigma| vertices and 9^|Sigma| ordered candidate pairs is exact at any fixed width. Buffer accepted positives with roles within the intended next profile, then read one rejected trigger; exact role coverage characterizes the edge. Tested equality with direct buffered corpus simulation on 285 target/width instances. At width one the 11/6 approximation extends to instances with local last-reset or saturated-output-equality certificates at each minimal class. This is weaker than a compulsory global marker and not unconditional. Ordinary lexicographic order fails for a five-letter example, even though some other order achieves the maximal output. Exhaustive four-letter and seeded five/six-letter tests are recorded separately, with no general proof inferred.
