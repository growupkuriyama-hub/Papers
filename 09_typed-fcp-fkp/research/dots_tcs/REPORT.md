# Round 5 daily — weighted second-level completeness

The same length-two regime that exhibits the exact-verification coNP boundary also realizes weighted minimum robust evidence at the second level. The proof first makes optional literal words recognize actual left roles in a particular inexact reachable output, then conditionally opens a satisfiable branch whenever some outer-variable pair was never selected. With the budget, only one choice for each existential variable can succeed; the remaining assignment is a universal counterexample search. Three positive polynomial-size costs suffice. This result is valid for fixed positive rank and fixed context width at least two with indexed variable alphabet and fixed finite grace. It does not establish unit-weight or fixed-alphabet second-level hardness.

Both directions were checked by local hostile rederivation. Literal finite traces, enumerated small role profiles and truth-table checks saved. The 28-page author-review draft remains unsubmitted. Author validation and independent human review pending.

---

# Round 5 overnight — exact verification dichotomy

A real length-two clause construction closes the hardness question for every fixed context width at least two (and every fixed positive rank), with a compulsory reset marker and all but one target word in the witness. This is coNP-completeness for exact robust witness verification, with indexed growing alphabet. Width one is polynomial in the same marked length-two setting. The proof uses shared poisons on consistent literal sets, clause letters that must be acquired by observed positive edges, and a baseline role that permits literal words without letting the designated missing word through. A separate weight restriction transfers coNP-hardness to weighted minimization. Sigma_2^P-hardness of general minimization, width-one unrestricted verification hardness, and fixed-alphabet verifier hardness remain open.

The fixed-six-letter unweighted minimum theorem was independently rederived locally. The new title is *Evidence Complexity of Distributional Learning: Witness Complexity and Order Separations*. The 26-page TeX and PDF are synchronized; author approval and external human review remain pending. Existing same-access, random order and bounded-activation results stay in the text.

---

# Round 5 — Witness Optimization and Order Separations

Strongest new result: unweighted MIN-ROBUST is NP-complete on an explicitly listed, recognizable class over a fixed six-letter alphabet for literal Dual_{1,1}. Each hypothesis is the exact induced relation on observed vertex tokens. The six-letter encoding leaves all raw cuts and candidate templates live: interval uniqueness certifies soundness, and a subtree substitution prevents generation of a missing vertex. Five-edge linearization from Karp's 3DM gives the covering reduction (and affine optimum identity). Full problem: NP-hard and in Sigma_2^P, not equated with either class. ROBUST-VERIFY remains generally coNP upper-bounded; hardness is open.

Structural results: exact length-two side-role profile gives FPT in alphabet size and polynomial exact verification with a compulsory reset marker. A reachable stale-pool counterexample explains why saturated exactness cannot replace actual traces. Homogeneous bounded activation gives a polynomial soundness verifier at fixed rank and length, width one, with marker. These hold independently of the exposure-only hard class. The earlier near-exhaustion and early-reset comparisons remain in the article, with separate local adversarial reproof recorded.

24-page English PDF and TeX synchronized. See [assessment](reviews/R5_FINAL_ASSESSMENT.md), [independence audit](literature/R5-related-and-independence.md), and [build](reviews/build-r5.md). Author validation and journal-specific compliance remain pending. No external action or submission.

---

# Round 2: matched-access robust and random-order evidence gap

**REVISE — main results materially stronger; priority and independent audit open.** The current English TeX and 38-page PDF are synchronized. No submission, main-branch change, or modification to other papers.

1. On one explicit fixed-alphabet rank-one family F_n whose maximum word length is 3n+3, standard Dual needs ≥2^n distinct positives for any order-independent correctness witness. To refute any proposed witness lacking a required test, at most three additional words suffice. This does not require activating all bad labels on a single small sample. Indeed from every polynomial explicit history there exists a polynomial correcting continuation when the seed/length/rank/width are bounded: the simultaneous frozen-pool obstruction cannot come from a polynomial pool.
2. Under the same original inputs, Boolean membership oracle, and ordinary CFG output, one uniform folded-residual learner needs at most four positive words, one from each of four interchangeable carrier groups. It does not use n, a target grammar, membership beyond the original oracle, or structural/equivalence queries. The common class contains nonregular centered languages. Witness-only MQ count O(n²), query length O(n), total symbols O(n³); through arbitrary histories query count scales with actual distinct observed volume and is not claimed to be bounded solely by witness size.
3. On the same uniformly shuffled finite positive text the folded learner is permanently correct by t observations with probability at least 1−4(15/16)^t. With probability tending to one the standard learner needs ≥2^((1−η)n) further distinct positives after its compulsory reset, for each fixed 0<η<1. The exact expected number of simultaneously unresolved activation tests at that reset is 2^n/30. This also avoids explaining away the result as a wait for the rare reset letter alone. This is not a lower bound against arbitrary learners.
4. A fixed-pool semantic characterization hits each false derivation support with a rejected item, with positive-factor coverage at the item level. It is a characterization, not a polynomial optimization algorithm. Atomic lower paths persist under KY2021 §3 with m=1, KY2023 Algorithm 1, and the specified fixed-start rank-one instance of Yoshinaka 2015 Algorithm 4.

**Originality so far.** Nothing in the new theorems uses #1's fixed-type Rec or deletion-family bounds. The control reduction (Takada 1987), live-state table ingredient (Angluin 1981), and fixed-pool counting/seed argument (Yoshinaka 2012/2015) are not claimed as new. The contribution under audit is the explicit common-class separation, short activation and random post-reset argument. The full 2011 DLT chapter has not been available from checked authorized sources; original KY2021 and KY2023 algorithms and Yoshinaka 2015 were inspected. A dedicated priority pass on regular-control inference combined with random-order lower bounds and an independent adversarial audit remain needed. A more compact TCS-oriented narrative could move much of the old long-word material to appendices after those checks.

Tests: exact finite DFA equivalence for n=2–8, on generic live covers/supersets and four selections per n; mathematical proof, not experiments, establishes the asymptotic claims. See the [four-cover log](experiments/r2-four-cover-check.md), [fallback proof](proofs/R2-C-sparse-and-recovery.md), [matched random proof](proofs/R2-A-C-four-carrier-cover.md), and [build record](reviews/build-r2.md).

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

## R5G: width-sensitive approximation

Locally verified: binary-weight minimum evidence is Sigma_2^P-hard to approximate within N^(1-epsilon) at every fixed width >=2 and fixed rank >=1 on length-two targets over growing indexed alphabets. A bounded-strength covering array compresses poison incidences; the gap transfers from the primary Succinct Set Cover result. Width one with a compulsory supplied marker has a weighted 11/6 greedy approximation: each item covers at most two letter requirements and one minimal predecessor class. Neither result settles unit-weight second-level completeness, fixed-alphabet exact verification hardness, or marker-free width one. See `proofs/R5G-approximation.md`, `proofs/R5G-width-one-approx.md` and `experiments/r5g-array-gap-check.log` for the proof, scope, and tests.

## R5H — Reachability and the marker-free boundary

The length-two output depends only on pooled role sets. A reset-time state graph with at most 4^|Sigma| vertices and 9^|Sigma| ordered candidate pairs is exact at any fixed width. Buffer accepted positives with roles within the intended next profile, then read one rejected trigger; exact role coverage characterizes the edge. Tested equality with direct buffered corpus simulation on 285 target/width instances. At width one the 11/6 approximation extends to instances with local last-reset or saturated-output-equality certificates at each minimal class. This is weaker than a compulsory global marker and not unconditional. Ordinary lexicographic order fails for a five-letter example, even though some other order achieves the maximal output. Exhaustive four-letter and seeded five/six-letter tests are recorded separately, with no general proof inferred.
