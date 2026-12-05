# PROJECT #2 — Semantic Universals, Round 1 — FULL (integrated)
## NO-GO (as a TCS #1-level flagship) — scores: (i) 45 / (ii) 63 / (iii) 40

Branch `project2/semantic-universals-research`, folder `research/project2-semantic-universals/round1/`. Base: origin/main 04b687c40cabd6afaed7520426af65a8aa0ff37d (verified 2026-12-05).

**Most valuable result (07, W1–W3).** Under Weber-noisy numerosity (log-count + N(0,σ²)), the asymptotic Bayes error of verifying a CQE quantifier depends only on its density profile ρ; it tends to ∫min(ρ,1−ρ) as σ→0, so *even number* (ρ≡1/2) stays at error 1/2 for every σ>0; for ρ=1_S with interior boundaries p_i the error is (2σ/√π)Σp_i(1−p_i)+o(σ). Consequences: Weber-verifiability is independent of automaton size (even: 2 states; most: non-regular), of bounded oscillation (a non-square counterexample) and of monotonicity (a monotone Presburger counterexample with error →1/6); it predicts *against* convexity (an edge-located non-convex meaning beats *most* and a centred convex one). Explains only the absence of parity-type determiners, and only under the hypothesis that simple determiners are verified by the approximate number system.

**Dissociation results (05).** B1: Gold text-learnability favours persistence, not scope monotonicity or smoothness (even *most* and *some* lack tell-tales in natural smooth classes). B2: extrapolation from small sets is governed by the observation monoid (t,p), not by universals. B3: under role-swap symmetry *not all* and *not only* have identical learning curves, so a conservativity learning advantage requires a role asymmetry (consistent with Knowlton et al.'s verb-frame null).



---

<!-- FILE: 00_PROGRESS.md -->

# 00_PROGRESS — Project #2 RESET / Semantic Universals Round 1

- Start: 2026-12-05 13:45 JST (Asia/Tokyo)
- Repository: growupkuriyama-hub/Papers (clone URL resolves to growupkuriyama-hub/papers)
- origin/main actual SHA at start (via `git ls-remote origin`): `04b687c40cabd6afaed7520426af65a8aa0ff37d`
  (coincides with the earlier base; verified, not assumed)
- Pre-existing branch `project2/semantic-universals-research`: NONE on origin at start (ls-remote checked).
  Created fresh from verified main.
- Other project2 branches seen (read-only, not modified): claude-strategy-review, hierarchical-observation-research,
  language-tradeoff-research, possible-human-grammars-research, poverty-of-stimulus-research.
- Write access: push of the start commit succeeded; verified with `git ls-remote` (18e2866…).

## Stage log
| Stage | Status | Notes |
|---|---|---|
| 0 history/permissions | done | branch created from verified main, push verified |
| 1 literature | done (round-1 depth) | 02, 03; 2026 Cognition paper READ-AUTO 2×; OSF raw data UNAVAILABLE (network) |
| 2 definitions + pre-registered enumeration | done | 01, 03, 09 committed (48243b2) before any experiment code |
| 3 routes A–E | done | 04 (A), 05 (B), 06 (C), 07 (D/Weber, main), E not attempted (12) |
| 4 verification | done | numerical checks of W1–W3, E3/E4 brute force; full rerun byte-identical (results_rerun_log.txt) |
| 5 adversarial review / decision / save | done | 13 (self-review, not independent), 14 **NO-GO**, 15 freeze |

## Final record
- Decision: **NO-GO** (flagship); scores (i) 45 / (ii) 63 / (iii) 40. Frozen with restart conditions (15).
- Full rerun of all code (rerun_all.sh): all six result files byte-identical to the first runs.
- Deviations from pre-registration: listed in 10 (H1 failed; H3 MDL clause failed; E4 harness fix; E5 tie bug fix, N_MC 2000; E6 pruning).
- External data: OSF gv25w [UNAVAILABLE] from the workspace (network); no data or PDFs stored.
- Deliverables: PROJECT2_SEMANTIC_UNIVERSALS_ROUND1_FULL.md (this folder); incremental bundle and ZIP are produced after the final commit — their verify/list-heads output and SHA are recorded in RESTORE_README.txt inside the ZIP (a bundle cannot contain its own record).


---

<!-- FILE: 01_PROBLEM_AND_LINGUISTIC_SCOPE.md -->

# 01 — Problem and linguistic scope

## 日本語要約
対象はタイプ⟨1,1⟩の一般化量化子。主張は三層に分ける：(i) 量化子一般の数学的性質、(ii) **単純限定詞**（語彙化された単一語）の普遍性、(iii) 新奇語の学習・検証実験。only（焦点副詞的）、逆比例 many、数詞（exactly n は語用論的上限の可能性）、量化副詞は別扱い。普遍性を満たすかどうかで単純語かどうかを決めない。

## Scope decisions (fixed before any theorem)

1. **Meaning space.** Primary: type ⟨1,1⟩ quantifiers on finite structures, *without* assuming ISOM/CON/EXT in the hypothesis space. Concrete layers:
   - Ω_raw: finite scenes (M, A, B, <, colour/shape features) — order- and identity-sensitive meanings (first k, last k) are representable.
   - Ω_4: QUANT-reduced: (a,b,c,d) = (|A∩B|, |A\B|, |B\A|, |M\(A∪B)|).
   - Ω_2: CQE-reduced number triangle: (a,b). Used **only** for results that are explicitly about the CQE class; every such use is flagged, because Ω_2 cannot express violations of CON/QUANT/EXT.
2. **Universals (definitions in 03).** CON, QUANT/ISOM, EXT, MON (right ↑/↓; left = persistence/antipersistence), CONV, smoothness, oscillation.
3. **Linguistic claims kept separate.**
   - (L1) all *simple determiners* are CON — contested cases: *only* (category), Westerståhl-*many* (reading). We do not decide these; results that need CON as data are conditional.
   - (L2) simple determiners are MON or conjunctions of MON (=CONV) (Barwise & Cooper). Numerals: "exactly n" may be pragmatic strengthening of "at least n".
   - (L3) simple determiners are QUANT (*first k* is not a simple determiner in English; it is complex).
   - We make **no** typological claim of our own; no typology corpus was consulted in this round ([UNAVAILABLE]-in-time).
4. **Observation levels** S0–S4 as in the brief; every theorem states its level (03 §2).
5. **Out of scope this round:** polyadic quantification, scope, Frege boundary (only literature pointers), colour/responsive predicates beyond a transfer-feasibility note (12).


---

<!-- FILE: 02_PRIMARY_LITERATURE.md -->

# 02 — Primary literature audit (Round 1)

Access date for all web items: 2026-12-05 (JST). Status labels:

- **[READ-AUTO]** full text was retrieved by an automated fetch tool that returns a model-generated
  extraction of the PDF/HTML, not the raw text. Numbers below were checked by **two independent
  extraction passes with different prompts** where marked (2×). This is weaker than a human
  line-by-line reading; nothing beyond the extracted content is claimed.
- **[ABSTRACT ONLY]** only abstract / repository metadata seen.
- **[KNOWN, original not checked]** standard result known from the literature; original not opened in this run.
- **[SECONDARY]** content known only via another paper's description.
- **[UNAVAILABLE]** could not be retrieved (reason given).

No PDF was downloaded into the repository (licences vary); only bibliographic data and our notes are stored.

## A. Core logic / semantics

| Item | Status | What we use | Remaining issue |
|---|---|---|---|
| Barwise & Cooper 1981, *Generalized quantifiers and natural language*, L&P 4:159–219 | [KNOWN, original not checked] | monotonicity universal incl. conjunctions of monotone (= convex) determiners; "lives on" (CON) | witness-set processing claims not re-checked |
| Keenan & Stavi 1986, *A semantic characterization of natural language determiners*, L&P 9 | [KNOWN, original not checked] | CON; expressive completeness of English determiners over finite universes via Boolean closure | exact definition of "lexical determiner" not re-checked |
| van Benthem 1986, *Essays in Logical Semantics* (ch. "Questions about quantifiers", "Semantic automata", doi 10.1007/978-94-009-4540-1_8) | [KNOWN, original not checked] | number tree; FO-definable CQE quantifiers = permutation-closed acyclic FA; PDA ↔ Presburger (additive arithmetic) | we restate only standard forms |
| Westerståhl 1984, *Some results on quantifiers*, NDJFL 25 | [ABSTRACT ONLY] | number-theoretic method; characterization of FO-definable quantifiers via monotonicity | — |
| Väänänen 1997, *Unary quantifiers on finite models*, JoLLI 6:275–304 | [READ-AUTO] (partial) | **Thm 8: Q definable from monotone quantifiers ⇔ boundedly oscillating** (EVEN excluded); "bounded monotone" (f_Q(n) ≤ k or ≥ n−k); Thm 22 on "at least one half" family | closest prior for our oscillation notion (§04, §07) |
| Väänänen & Westerståhl 2002, *On the expressive power of monotone NL quantifiers over finite models*, JPL 31:327–358 | [SECONDARY] (cited by Gierasimczuk 2009) | monotone definability | not opened |
| Peters & Westerståhl 2006, *Quantifiers in Language and Logic* | [KNOWN, original not checked] | CON/EXT/ISOM definitions, smoothness, CE = CON+EXT+ISOM | — |
| van Benthem & Icard, *Interleaving logic and counting*, BSL 29:4 (2023); arXiv:2507.05219 (2025) | [READ-AUTO] (first 100k chars) | Thm 3: binary quantifiers definable in MFO(#) = FO(⟨N,>⟩)-expressible (covers most); MSO(#) ↔ semilinear (Presburger); cites Kanazawa 2013 for PDA-recognized permutation-invariant languages | §9.5 semantic automata part not read |
| Kanazawa 2013 (Amsterdam Colloquium), monadic quantifiers recognized by deterministic PDA | [SECONDARY] (via van Benthem–Icard) | arithmetical description of PDA-recognized permutation-invariant languages | not opened |
| Mostowski 1998, *Computational semantics for monadic quantifiers*, JANCL 8 | [KNOWN, original not checked] | FA ↔ FO + divisibility quantifiers | — |
| Keenan & von Fintel 2018, *Determiners, conservativity, witnesses*, J. Semantics 35(1):207–217, doi 10.1093/jos/ffx018 | [ABSTRACT ONLY] | refutes Fortuny's (retracted) Witness Set Constraint: *only* and Westerståhl-*many* do not satisfy it; weakenings admit unattested determiners | CON-violating candidates remain *only* (if a determiner) and proportional *many* |
| Romoli 2015 (CON via copy theory) | [SECONDARY] (via Ramotowska et al. 2026; Steinert-Threlkeld & Szymanik 2026 survey) | structural (syntax–semantics interface) account of CON | not opened |

## B. Learning-theoretic (formal)

| Item | Status | Content | Remaining |
|---|---|---|---|
| Tiede 1999, *Identifiability in the limit of context-free generalized quantifiers*, J. Lang. Comput. 1:93–102 | [SECONDARY] via Costa Florêncio 2002 and Gierasimczuk 2009 | left-upward-monotone (persistent) quantifiers identifiable from positive data; Presburger subclasses | original not opened; Gierasimczuk describes it as "FO-definable persistent" — discrepancy noted |
| Costa Florêncio 2002, *Learning generalized quantifiers* | [READ-AUTO] (academia.edu page) | Prop.1 (Tiede): left-up-monotone learnable from text; finite-thickness classes B_n; Thm 16: Presburger disjunctions of k basic formulas learnable; class of all GQs superfinite ⇒ not learnable; Clark 1996: FO GQs learnable with MAT | — |
| Gierasimczuk 2007 (TbiLLC 2005, LNCS 4363) and 2009 (*Identification through inductive verification*, LNCS 5422; ILLC PP-2008-46) | [READ-AUTO] (2009) | verifiability with certainty for MON↑+EXT / PER CE quantifiers; c.e. classes of verifiable hypotheses identifiable; data = membership bits (informant-like) | no negative results |
| Clark 2011 (Handbook chapter, semantic automata learning) | [KNOWN, original not checked] | — | — |

## C. Cognitive / computational explanation of universals

| Item | Status | Content used |
|---|---|---|
| Hunter & Lidz 2013, J. Semantics 30(3):315–334, doi 10.1093/jos/ffs014 | [SECONDARY] (via Spenader & de Villiers; Mhasawade et al. 2018) | 20 4–5-year-olds; *gleeb* = not all (CON) vs not only (non-CON); learning only in CON condition |
| Spenader & de Villiers 2019 (Amsterdam Colloquium 22) | [ABSTRACT ONLY] | adult replication: no CON advantage; children: neither learned *not all / not only*; known meanings *all / only* learned equally |
| Knowlton, Trueswell & Papafragou (Amsterdam Colloquium 23), *New evidence for the unlearnability of non-conservative quantifiers* | [READ-AUTO] | adults (~60/exp.): *all but one* (CON) vs *outnumbers by one* (non-CON); CON advantage in Exps 1–3; **no difference when gleeb is a verb (Exp 4, p = .601)** — difficulty is specific to the determiner frame |
| Steinert-Threlkeld & Szymanik 2019, S&P 12(4), doi 10.3765/sp.12.4 | [ABSTRACT ONLY] | LSTM verification learning; explains MON and QUANT; suggests CON has a different source |
| Steinert-Threlkeld & Szymanik 2020, *Ease of learning explains semantic universals*, Cognition | [SECONDARY] | quantifiers and colour convexity |
| van de Pol, Lodder, van Maanen, Steinert-Threlkeld & Szymanik 2023, Cognition 232:105150 | [ABSTRACT ONLY] | MDL in a logical grammar: universal-satisfying quantifiers shorter; approx. Kolmogorov: monotone lower |
| Carcassi, Steinert-Threlkeld & Szymanik 2021, Cogn. Sci. 45(8):e13027 | [ABSTRACT ONLY] | iterated learning with NN agents: monotone quantifiers emerge |
| Steinert-Threlkeld 2021, Entropy 23(10):1335 | [ABSTRACT ONLY] | simplicity/informativeness Pareto; degrees of universals; more-monotone closer to frontier |
| Gierasimczuk, Kalociński, Rakowski & Uszyński 2023, JoLLI 32(4):569–600 | [READ-AUTO] (first 100k chars) | **closest prior for §07**: language-coordination simulations, numeric (1–20) and quotient stimuli; ANS as Gaussian units with sd 0.1·n; convexity dominates; ANS boosts monotonicity; propositions: quotient-sensitive ⇒ ISOM; MON↑ quotient-sensitive ⇒ smooth. **Simulation only; no analytic error law.** |
| Deschamps, Agmon, Loewenstein & Grodzinsky 2015, Cognition 143:115–128 | [ABSTRACT ONLY] | verification of more/less-than-half follows Weber's law; polarity effect |
| Ramotowska, van Maanen & Szymanik 2026, *Adult learning of a novel quantifier tracks semantic universals*, Cognition 273:106523 (online 2026-03-15), doi 10.1016/j.cognition.2026.106523 | **[READ-AUTO 2×]** via open repository copy (iris.unitn.it) | see §C.1 |
| Steinert-Threlkeld & Szymanik (2026), *Computational Explanations of Semantic Universals*, arXiv:2611.15804 | [READ-AUTO] (~200k of 211k chars) | survey: ease of learning ("temperature" not "fencing-in"), iterated learning, MDL, efficient communication; CON possibly interface-based; **does not treat Gold/PAC, semantic automata, or generalization to unseen set sizes**; proposes dissociation designs (necessary factors: representation / organization / communication / transmission) |
| Haberland & Steinert-Threlkeld 2025 (SALT 35), *Quantifiers that are more monotone are easier to learn* | [SECONDARY] | — |
| Steinert-Threlkeld & Szymanik 2026, *Cognitive thermometers*, arXiv:2610.10724; Ranjan & Steinert-Threlkeld 2026, arXiv:2602.02821 | [SECONDARY] (reference list only) | — |

### C.1 Ramotowska et al. 2026 — extracted facts (two independent passes agree)

- Between-subjects, Prolific, N = 372 after exclusions (395 recruited; 23 excluded on the secondary task). Per condition:
  at least 3 (49), at most 2 (44), between 3 and 6 (46), even number (46), the first 3 (50), the last 3 (47), not all (44), not only (46).
- Training 84 trials (7 × 12, feedback "Correct!" 1 s / "Wrong!" 3 s), test 12 trials (6 T / 6 F) without feedback.
- Sentence frame "Gleeb of the SHAPES are COLOR"; 1–8 objects; MON/CONV/QUANT items: one shape type, 0–8 targets, 0–7 fillers; CON items: two shape types, ≤4 each, one target-type figure in the target colour always present. Display duration **not reported** (cannot tell whether counting was possible).
- Test accuracy: at least 3 **81%**, at most 2 **67%**, between 3 and 6 **67%**, even **58.2%**, first 3 **69.8%**, last 3 **70%**, not all **66.6%**, not only **52.5%** (chance).
- Mixed-effects logistic regression (glmer, by-subject intercept, Tukey). at least 3 > at most 2 (β = 0.85), > between (β = 0.90), > even (β = 1.27); at most 2 vs between n.s.; **between vs even n.s. (β = 0.37, p = .36)**; at least 3 > first 3 / last 3 (β ≈ 0.65); not all > not only (β = 0.78, p = .002).
- Zero-target accuracy: 50% for at most 2 and even vs ~87% for the other two (empty-set/witness effect, authors' interpretation).
- Quantity effect not robust after controlling learner strategy groups; ~49% did not exceed chance even on monotone items; strategy coding κ = 0.713.
- Data: OSF https://osf.io/gv25w (Dataset link). **Raw data [UNAVAILABLE] in this run**: the workspace network blocks osf.io (curl status 000), and the web-fetch tool received only the OSF JavaScript shell. No re-analysis of trial-level data was done; all numbers above are reported values.

## D. Search log (queries run)

semantic-universals learnability 2025; Ramotowska et al. 2026; van de Pol MDL; Keenan–von Fintel; semantic automata monotone FO; Tiede 1999; Gierasimczuk; Carcassi 2021; Steinert-Threlkeld 2021; Hunter & Lidz 2013; ANS + universals; oscillation/parity/Weber.
Not yet run in this round (recorded honestly): property testing of GQs; quantifier typology corpora; responsive predicates beyond the survey's summary; colour-convexity originals (Gärdenfors, Jäger, Regier). E-route claims are therefore limited (§12).

## E. Consequences for novelty

1. *Bounded oscillation* (Väänänen 1997) already characterises closure of monotone quantifiers under FO-definability. Any "switch-count" or Boolean-degree result is **[KNOWN]** in substance.
2. Positive-data learnability of persistent quantifiers is **[KNOWN]** (Tiede 1999 via secondary).
3. ANS → monotonicity/convexity has been **simulated** (Gierasimczuk et al. 2023) but, in what we could read, no analytic error law, no oscillation lower bound, and no prediction that dissociates convexity from Weber-optimality. This is the gap §07 targets.
4. The 2026 survey explicitly lacks formal-learning-theory, automata and unseen-size generalization: §05 targets that gap with dissociation (necessity) results.


---

<!-- FILE: 03_KNOWN_RESULTS_AND_OBSERVATION_MODELS.md -->

# 03 — Definitions, known results, observation models

## 1. Definitions (English, self-contained)

A *type ⟨1,1⟩ quantifier* Q assigns to each finite set M a relation Q_M ⊆ P(M)×P(M).

- **CON**: Q_M(A,B) ⇔ Q_M(A, A∩B).
- **EXT**: if A,B ⊆ M ⊆ M′ then Q_M(A,B) ⇔ Q_{M′}(A,B).
- **ISOM/QUANT**: for bijections f: M→M′, Q_M(A,B) ⇔ Q_{M′}(f[A], f[B]). (Relative to structures with only the two predicates; with order or features present, ISOM w.r.t. the richer signature is a different, weaker condition.)
- Under ISOM, Q is a function of (a,b,c,d) = (|A∩B|,|A\B|,|B\A|,|M\(A∪B)|). Under CON+ISOM+EXT ("CQE"), Q is a function of (a,b) — the **number triangle** representation; write Q ⊆ ℕ² and n = a+b = |A|. [KNOWN: van Benthem 1986; Westerståhl 1984]
- **Right MON↑**: B ⊆ B′, Q(A,B) ⇒ Q(A,B′). For CQE: (a,b) ∈ Q, b ≥ 1 ⇒ (a+1,b−1) ∈ Q. Threshold function f_Q(n) = min{a : (a,n−a) ∈ Q} (∞ if none); Q right-MON↑ iff each row is a final segment.
- **CONV** (right): B ⊆ B′ ⊆ B″, Q(A,B), Q(A,B″) ⇒ Q(A,B′). CQE: each row is an interval.
- **Persistence (left MON↑, "PER")**: A ⊆ A′ ⇒ (Q(A,B) ⇒ Q(A′,B)). CQE: Q is an up-set of (ℕ², ≤×≤).
- **Smoothness** (Peters–Westerståhl): CQE, (a,b) ∈ Q ⇒ (a+1,b) ∈ Q and (a,b) ∈ Q, b ≥ 1 ⇒ (a,b−1) ∈ Q (we use this "↑SE + ↓NW" form; equivalently Q is an up-set of the order (a,b) ⪯ (a′,b′) :⇔ a ≤ a′ ∧ b ≥ b′). Smooth ⇒ right MON↑.
- **Oscillation** (Väänänen 1997): sw_n(Q) = #{a < n : Q(a,n−a) ≠ Q(a+1,n−a−1)}. Q is *boundedly oscillating* if sup_n sw_n(Q) < ∞. MON ⇔ sw_n ≤ 1 with the right orientation; CONV ⇔ pattern 0*1*0* (sw_n ≤ 2).

## 2. Observation levels (fixed for all theorems)

| Level | Learner receives | Used in |
|---|---|---|
| S0 | utterances only | not used (no claim made) |
| S1⁺ | **text**: an enumeration of scenes in which "Det A B" is true (positive data), roles A/B given by syntax | §05 Thm B1 |
| S2 | i.i.d. or adversarial labelled scenes (scene, truth value) | §05 Thm B2, §07 |
| S2[≤N] | S2 restricted to scenes with \|A\| ≤ N (or \|M\| ≤ N) | §05 Thm B2 |
| S2-W | S2 where the scene is perceived through Weber-noisy numerosity (§07) | §07 |
| S3 | membership/equivalence queries | only as baseline (Clark 1996: FO GQs MAT-learnable [SECONDARY]) |
| S4 | full truth table / oracle | only as control |

Raw-scene vs reduced representation is a separate axis; it is stated per result.

## 3. Known results used as baselines (not claimed)

K1 [KNOWN] CQE ⇔ number-triangle representation.
K2 [KNOWN, van Benthem 1986] CQE Q is FO-definable ⇔ its language over {1 = A∩B, 0 = A\B} is accepted by a permutation-closed acyclic DFA; FA-recognizable ⇔ (Mostowski 1998) FO + divisibility; PDA-recognizable ⇔ Presburger-definable (for type ⟨1,1⟩ CQE).
K3 [KNOWN, Mezei's theorem] A subset of ℕ² is recognizable (by a finite monoid via ℕ²→M) ⇔ finite union of X×Y with X,Y ultimately periodic. Commutative regular CQE quantifiers ⇔ recognizable subsets of ℕ².
K4 [KNOWN, Väänänen 1997 Thm 8] Q definable in FO(monotone quantifiers) ⇔ boundedly oscillating. ⇒ *even* is not definable from monotone quantifiers at all.
K5 [KNOWN] Boolean operations preserve CON; negation flips MON direction; conjunction of ↑ and ↓ gives CONV; *exactly k* = at least k ∧ at most k.
K6 [KNOWN, Gold 1967] In S2 (informant) every r.e. class with uniformly decidable membership is identifiable in the limit; hence S2 identifiability never distinguishes universals — only rates/priors can.
K7 [KNOWN, Angluin 1980] Text-identifiability of an indexed family ⇔ every member has a finite tell-tale.
K8 [KNOWN, Tiede 1999 via secondary] Persistent quantifiers are text-identifiable.
K9 [KNOWN, two-point method] If Q, Q′ agree on supp(P), no learner distinguishes them under P.
K10 [KNOWN, Presburger] Every Presburger-definable function ℕ→ℕ is eventually quasi-linear: ∃p, N₀ and rationals α_r, integers-valued affine pieces such that for n ≥ N₀, n ≡ r (mod p): f(n) = α_r n + β_r (with α_r p ∈ ℤ). (Standard consequence of quantifier elimination / semilinearity of graphs.)

## 4. Information-accounting rule

Ω_2 hard-codes CON+QUANT+EXT; any learnability comparison run on Ω_2 says nothing about those three universals. All CON comparisons in this round are run on Ω_4 or Ω_raw. Order-sensitive meanings live only in Ω_raw.


---

<!-- FILE: 04_ALGEBRAIC_CLASSIFICATION.md -->

# 04 — Algebraic classification (Route A)

## 日本語要約
ルート A は**ほぼ既知の領域に落ちた**。新規に証明したのは二つの補題で、いずれも民間伝承（folklore）レベルの可能性が高い：
- A2：有限モノイドで認識される（= 有限オートマトンで計算可能な）右上向き単調 CQE 量化子は、閾値が行の両端から定数以内（Väänänen の「有界単調」）。比率型（most）は有限状態では不可能。
- A1：滑らかな（smooth）Presburger 定義可能量化子は**唯一の漸近比率 α** を持ち、閾値 = αn + 有界な周期補正。基数型（α=0,1）と比率型（0<α<1）の二種類しかない。
語彙化の説明力：A1 は「some/at least k/all/most」型の分類を与えるが、単調性そのものは仮定（smooth ⊂ MON）なので普遍性の説明ではない。§07 C5 で知覚雑音と結合して初めて使われる。

All statements are in the CQE layer Ω₂ (03 §4).

**Lemma A2 (recognizable ∩ right-MON↑ ⇒ bounded monotone) [PROVED IN THIS RUN; likely folklore — cf. Väänänen 1997 "bounded monotone", van Benthem 1986].**
Let Q ⊆ ℕ² be recognized through ν×ν: ℕ² → C_{t,p}×C_{t,p} (ν(x) = x for x < t+p, else t + ((x−t) mod p)), and right-MON↑. Then for n ≥ 2t+2p either f_Q(n) ≤ t or f_Q(n) ≥ n − t − p + 1; which case occurs depends only on n mod p.

*Proof.* In the zone Z = {(a,b): a ≥ t, b ≥ t+p}, set x_i = (a+i, b−i), i = 0..p. All x_i lie in {a ≥ t, b ≥ t} and x_p ≡ x_0 under ν×ν, so Q(x_p) = Q(x_0). MON↑ gives Q(x_i) ⇒ Q(x_{i+1}). If some Q(x_i) holds, then Q(x_p) = Q(x_0) holds and hence all Q(x_j). So Q is constant along anti-diagonal steps inside Z; on row n the zone segment is a ∈ [t, n−t−p], non-empty for n ≥ 2t+p, and Q is constant on it. If true, MON gives f_Q(n) ≤ t; if false, f_Q(n) > n−t−p. The value on the zone segment depends on (ν(a), ν(n−a)) for one a, hence (shifting a by p) only on n mod p. ∎

Consequence: FA-computable monotone CQE quantifiers have no interior proportion boundary (profile ρ ∈ {1_{[0,1]}, 0} per residue class) — *most* is out of reach of finite memory. [KNOWN in substance: van Benthem 1986]

**Lemma A1 (smooth ∩ Presburger ⇒ unique asymptotic proportion) [PROVED IN THIS RUN, modulo K10; likely folklore].**
Let Q be smooth (03 §1) and Presburger-definable. Then either Q has only finitely many non-empty rows, or there are α ∈ [0,1] ∩ ℚ, a period P ≥ 1, N₀ and rationals β_0..β_{P−1} with
 f_Q(n) = αn + β_{n mod P} for all n ≥ N₀ (in particular |f_Q(n) − αn| is bounded).

*Proof.* Smoothness gives (i) (a,b) ∈ Q ⇒ (a+1,b) ∈ Q, so row n non-empty ⇒ row n+1 non-empty and f(n+1) ≤ f(n)+1; (ii) (a,b) ∈ Q, b ≥ 1 ⇒ (a,b−1) ∈ Q, so f(n−1) ≤ f(n) when row n is non-empty with f(n) < n (if f(n) = n, the point (n,0) gives nothing in row n−1 but then f(n−1) ≤ n−1 < n trivially or row n−1 is empty; in all cases f is non-decreasing on the eventually non-empty rows: f(n) ≤ f(n+1) ≤ f(n)+1). f is Presburger-definable (f(n) = min{a ≤ n : Q(a, n−a)}), so by K10 it is eventually quasi-linear: f(n) = α_r n + β_r for n ≡ r (mod P), n ≥ N₀. The increments f(n+1) − f(n) = (α_{r+1} − α_r) n + const lie in {0,1} for all large n ≡ r, which forces α_{r+1} = α_r for every r. Hence a single slope α, and 0 ≤ α ≤ 1 because 0 ≤ f(n) ≤ n. (The β_r are rational, in general not integers: *most* has f(n) = ⌊n/2⌋+1, i.e. α = 1/2, β = 1 on even and 1/2 on odd n.) ∎

Corollary: with respect to any row-mixture prior, Q has density profile ρ = 1_{[α,1]} (§07). Examples: *some* (α=0, β=1), *at least k* (α=0), *all* (α=1, β=0), *all but k* (α=1, β=−k), *most* (α=1/2, f(n) = ⌊n/2⌋+1), *at least half* (f(n) = ⌈n/2⌉).

**Not achieved (A★).** We found no classification theorem that separates attested from unattested meanings *without* assuming MON/smoothness. Syntactic-monoid translations of MON (ordered monoids), permutation closure (commutative monoids) and EXT/CON (letter deletion) are [BASELINE] translations, recorded in 03 K2–K3. Route A is closed for this round as **[FAILED ROUTE: reduces to known semantic-automata theory]**, except for A1/A2 used as lemmas in §07.


---

<!-- FILE: 05_LEARNABILITY_AND_GENERALIZATION.md -->

# 05 — Learnability and generalization (Route B): three dissociation results

## 日本語要約
学習可能性で普遍性を説明する路線について、**どのデータ体制でも普遍性が単独では出てこない**ことを三つの命題で示した（いずれも証明は初等的で、強さは「切り分け」にある）。
- B1（正例のみ S1⁺）：Gold の意味で正例から同定可能なのは**持続性（左上向き単調）**クラスで、これは普遍性ではなく（all/no/most が違反）非凸な意味も含む。右単調クラスも滑らかクラスも、有限変更で閉じていれば**正例から同定不可能**（most や some でさえ tell-tale を持たない）。
- B2（小集合だけの S2[≤N]）：未知サイズへの外挿保証を決めるのは有限モノイドの大きさ (t,p) で、単調性ではない（偶数は 2 で十分、at least 25 は 25 必要）。
- B3（役割交換対称性）：A/B の役割を交換する対称性をもつ場面分布と学習器では、not all と not only の学習曲線は**厳密に一致**する。保存性の学習優位は、役割の非対称（限定詞の統語枠・場面分布）からしか生じ得ない。Knowlton らの「動詞枠では差が消える」結果と整合。

## B1 — Text learnability does not track the universals [PROVED IN THIS RUN; ingredients KNOWN]

Level S1⁺, layer Ω₂ (CQE assumed; this only weakens the negative parts). Identification in the limit from text (Gold); K7 (Angluin) is used in its "no tell-tale ⇒ not identifiable" direction, which holds for arbitrary classes.

**(i)** The class PER of *all* persistent CQE quantifiers (up-sets of (ℕ², ≤×≤)) is identifiable from text by the learner "output the up-closure of the data". *Proof.* Dickson's lemma: every up-set U has a finite set of minimal elements B(U), and U = ↑B(U). The learner's hypothesis is always ⊆ U and equals U once B(U) has appeared. ∎ [KNOWN in substance: Tiede 1999 via secondary sources]
PER contains non-convex members, e.g. {a ≥ 2 or b ≥ 2} (row 2 = T F T), and excludes *all, no, most, at most k*.

**(ii)** Let 𝓜 be a class of right-MON↑ CQE quantifiers closed under deleting a single point that is the minimum of its row (a "single-row raise"). If Q ∈ 𝓜 has infinitely many non-empty rows, Q has no tell-tale in 𝓜; hence 𝓜 is not text-identifiable. *Proof.* Given finite T ⊆ Q, pick a non-empty row n₀ beyond all rows met by T and delete (f_Q(n₀), n₀ − f_Q(n₀)); the result Q′ ∈ 𝓜 satisfies T ⊆ Q′ ⊊ Q. ∎
Closure holds for: all right-MON↑; right-MON↑ ∩ FA-recognizable; right-MON↑ ∩ Presburger; right-MON↑ ∩ FO (finite modifications preserve each).

**(iii)** Smooth classes. Let 𝓢 be a class of smooth CQE quantifiers closed under deleting a ⪯-minimal element and under "cutting a column tail" Q ↦ Q \ {(k, b) : b ≥ b₀} whenever the result is smooth. Then *most* (if in 𝓢) and *some* (if in 𝓢) have no tell-tale. *Proof.* *most*: its ⪯-minimal elements are (m+1, m), m ≥ 0 — infinitely many; removing a minimal element of an up-set leaves an up-set; choose one beyond T. *some*: Q′ = {a ≥ 2} ∪ {(1,b) : b < b₀} is smooth (checked directly: (1,b) with b < b₀ goes to (2,b) and (1,b−1)), Q′ ⊊ *some*, and contains any finite T once b₀ exceeds T's b-values. ∎ Smooth ∩ FO and smooth ∩ Presburger satisfy both closures (finite / definable modifications).
E4 (10) re-checks the three constructions on truncations: 200/200 each.

**Reading.** In the only regime where Gold-style learnability discriminates classes at all (positive data; with informant data K6 makes everything recursive identifiable), it favours *persistence*, which is not a semantic universal and admits non-convex meanings, and it disfavours exactly the scope-monotone and smooth classes that the universals describe. So "learnability from positive data" cannot be the explanation of MON — a negative result that, as far as we found, is not stated in Tiede (1999) [secondary], Gierasimczuk (2009) or the 2026 survey (which does not treat Gold learning).

## B2 — Extrapolation from small sets is governed by monoid size, not by universals [PROVED IN THIS RUN; elementary]

Level S2[≤N], layer Ω₂.
**(i) No-go.** For every CQE Q, every N, and each of the classes right-MON↑, right-MON↓, CONV, smooth, PER (each intersected with FO or Presburger), there is Q′ ≠ Q in the same class(es) as Q that agrees with Q on all scenes with |A| ≤ N. *Proof.* Modify Q on one row n > N inside the class (raise/lower one threshold, or for PER add the up-closure of one point of size > N, which only adds points of size > N). ∎ [two-point method, KNOWN]
**(ii) Positive.** If Q, Q′ are both recognized through ν×ν into C_{t,p}×C_{t,p} and agree on all (a,b) with a+b ≤ 2(t+p) − 2, then Q = Q′; the bound is tight. *Proof.* Membership depends only on (ν(a), ν(b)) and every class has a representative in [0, t+p)², of size ≤ 2(t+p)−2; two quantifiers differing only on the class of (t+p−1, t+p−1) first differ at size 2(t+p)−2. ∎ E3 confirms by brute force for (t,p) ∈ {(0,1),(1,1),(0,2),(1,2),(2,1)}.
**(iii) Dissociation.** *even* vs *odd*: horizon 0 (they differ at size 0). *at least 25* vs *at least 26* (both MON, FO): first difference at size 25. Monotonicity buys no extrapolation guarantee; small (t,p) does, and parity has the smallest.

## B3 — Converse symmetry: conservativity cannot come from the truth function alone [PROVED IN THIS RUN; trivial equivariance]

Level S2, layer Ω₄ or Ω_raw (CON **not** assumed). Let τ swap the roles of the two predicates: τ(M,A,B) = (M,B,A), and Q^τ(A,B) := Q(B,A). Note *only*(A,B) = *all*(B,A), so *not only* = (*not all*)^τ.

**Proposition.** If the scene distribution 𝒟 is τ-invariant and the learner L is τ-equivariant (L(τ·data) = τ·L(data), e.g. a Bayesian learner with a τ-invariant prior over a τ-closed hypothesis class), then for every k and every loss that is τ-invariant, the expected loss after k samples is the same for target Q and target Q^τ.
*Proof.* The map (sample sequence, test scene) ↦ τ(·) pushes the k-sample experiment for Q^τ onto the experiment for Q and preserves 𝒟^{⊗(k+1)}; equivariance carries predictions along. ∎
**Consequence.** Any learning advantage of *not all* over *not only* must come from a role asymmetry — in the data (which scenes occur, which set is small or attended) or in the learner (the determiner frame marks A as restrictor). It cannot be an intrinsic simplicity of the conservative truth function. This aligns with Knowlton, Trueswell & Papafragou (Exp 4: no difference when *gleeb* is a verb) and with interface/structural accounts (Romoli; restricted quantification), and against a purely learnability-based explanation of CON. E5: symmetric prior → identical curves within MC error; our reconstruction of the 2026 CON-item distribution (asymmetric) → the ideal learner is better on *not only* for k ≤ 3 (base-rate effect) and better on *not all* from k ≈ 5 on (k = 8: 0.973 vs 0.946; see 10). The reconstruction is ours; the actual generator is not published in what we read.

## What B does *not* deliver (B★)

No uniform theorem was found in which independently motivated observation + bias yield MON (or CON) as a consequence. B1–B3 are **necessity/dissociation** results: they identify that (a) a numerical-order prior and (b) a uniformity prior (small observation monoid / description length) are both indispensable for any learnability account of MON, and that (c) a role asymmetry is indispensable for any learnability account of CON. These are the "necessary-factor" questions that Steinert-Threlkeld & Szymanik (2026) list as open; our answers are elementary.


---

<!-- FILE: 06_COMPOSITION_AND_LEXICALIZATION.md -->

# 06 — Composition and lexicalization (Route C)

## 日本語要約
ルート C は今回**既知結果に還元され、新規命題なし**。単調量化子から FO 定義で作れる意味は有界振動の意味と一致する（Väänänen 1997 定理 8）。「切替点の数 = 単調生成元の必要数」という素朴な命題もこの既知定理の系であり、旗艦にならない。語彙目録の最適性（C★）は、費用関数を固定すると MDL/効率的コミュニケーション（Steinert-Threlkeld 2021）の言い換えに近づき、独立の識別予測を今回は作れなかった。

1. [KNOWN] Boolean closure: CON preserved; MON direction flips under outer negation; CONV = MON↑ ∧ MON↓ (Barwise & Cooper's monotonicity universal is stated for conjunctions of monotone determiners).
2. [KNOWN, Väänänen 1997 Thm 8] Definable from monotone quantifiers ⇔ boundedly oscillating. Elementary special case we re-derived and do **not** claim: a Boolean combination of k right-MON↑ quantifiers has sw_n ≤ k on every row, and with the starting value fixed by f(0,…,0); so *even* is not a finite Boolean combination of monotone quantifiers.
3. [OBSERVATION] Lexical cost vs compositional cost: in our DSL (E6) *between 3 and 6* has size 7 against 3 for *at least 3*; *even* has size 2 (the smallest of all non-trivial targets). Any MDL-style lexicalization criterion that includes a parity primitive therefore predicts *even* to be easy; one that excludes it must justify the exclusion independently. §07 supplies one such independent justification (Weber noise), but only for ANS-verified meanings.
4. [FAILED ROUTE] C★ (characterizing optimal lexica under fixed operations, with a structural separation robust to the cost function) was not attempted beyond the observation that E6 rankings flip when a primitive is added or removed; we did not find a cost-function-free statement.


---

<!-- FILE: 07_INVARIANCE_AND_COMMUNICATION.md -->

# 07 — Weber-noisy verification: density profiles, the boundary law, and dissociations (Route D/B)

## 日本語要約
近似数量システム（ANS）のウェーバー則（数の対数に一定幅の雑音）という**独立に確立した知覚制約**の下で、CQE 量化子を検証する最適誤り率を解析した。
主結果：(W1) 集合サイズ n→∞ の極限でのベイズ誤りは、量化子の**密度プロファイル** ρ（比率 p=a/n ごとの真の割合）だけで決まる連続問題の誤りに収束する。(W2) σ→0 の極限誤りは ∫min(ρ,1−ρ)。よって偶数（ρ≡1/2）は**どんな σ>0 でも漸近的に検証不能（誤り 1/2）**。(W3) ρ=1_S（境界 p_i が有限個）なら誤り = (2σ/√π)Σ p_i(1−p_i) + o(σ)（境界法則）。
帰結：ウェーバー頑健性は、オートマトン複雑性（偶数は 2 状態、most は非正則）とも、振動の有界性（Väänänen）とも、単調性とも**独立**（両方向の反例あり）。凸性は予測されない（端に境界をもつ非凸「10%未満か90%超」が凸「40–60%」や単調「most」より安い）。上下単調の非対称も予測しない。CON・QUANT は観測モデルに埋め込まれているので説明しない。**説明できるのは「密に振動する意味（parity, mod k）が単純限定詞にならない」ことと、「滑らかな Presburger 量化子の中で基数型（some, at least k, all）が最安」という二点のみ**（後者は ANS 経由の検証という仮定つき）。

## 1. Model (S2-W, CQE layer — CON/QUANT/EXT are *assumed* by the observation; see 03 §4)

Scene priors: a sequence (P_N)_N of *row mixtures*: P_N picks a size n from a distribution w_N supported on {n ≥ N}, then a uniform on {0,…,n}, b = n − a. (Single row n = N and "n uniform on [N, 2N]" (used in E2b) are special cases; the continuum statements use a general density g; g ≡ 1 here.)
Weber observation with noise σ > 0 and exact range s ≥ 0: a count k ≤ s is observed exactly, a count k > s as Y_k = log k + σZ, Z ~ N(0,1), independently for a and b.
*Ratio observer*: for a, b > s it observes only R = (log a + σZ₁) − (log b + σZ₂) = logit(a/n) + ε, ε ~ N(0, s²_σ), s_σ := σ√2. (Any verifier using both noisy counts does at least as well; numerically the two coincide asymptotically, E2b.)
err*_n(Q; σ) := inf_V P(V(O) ≠ Q(a, n−a)), the Bayes error.

**Definition (density profile).** Q (CQE) has density profile ρ: [0,1] → [0,1] (measurable) w.r.t. (P_N) if for every interval J ⊆ [0,1],
 P_N( a/n ∈ J and Q(a, n−a) ) → ∫_J ρ(p) dp (N → ∞).
(For a single row this reads (n+1)⁻¹·#{a ≤ n : a/n ∈ J, Q(a,n−a)} → ∫_J ρ.)
Examples: proportional Q_S(a,b) = [a/(a+b) ∈ S] has ρ = 1_S; *at least k* and *some* have ρ ≡ 1; *even* has ρ ≡ 1/2; *a is not a perfect square* has ρ ≡ 1.

Notation: ℓ = logit p, h(ℓ) := p(1−p) (density of ℓ when p is uniform), ρ̃(ℓ) := ρ(p), φ_s = N(0,s²) density,
F₁ := (h ρ̃) * φ_s, F₀ := (h(1−ρ̃)) * φ_s, and E(ρ; σ) := ∫_ℝ min(F₁, F₀) dx with s = σ√2.

## 2. Theorems

**Theorem W1 (asymptotic Bayes error) [PROVED IN THIS RUN].** If Q has density profile ρ w.r.t. (P_N) then for the ratio observer and every σ > 0, every fixed s,
 lim_{N→∞} err*_{P_N}(Q; σ) = E(ρ; σ).

*Proof.* Scenes with a ≤ s or b ≤ s have P_N-mass ≤ 2(s+1)/(N+1) → 0, so they change the Bayes error by o(1). For the remaining scenes R has density φ_s(x − λ) with λ = logit(a/n), which depends on the scene only through a/n. Hence err* = ∫ min(F₁ᴺ, F₀ᴺ) dx + o(1), where F_qᴺ(x) = ∫ ψ_x dμ_qᴺ, μ₁ᴺ := law under P_N of a/n restricted to {Q(a,n−a), s<a<n−s} (μ₀ᴺ likewise for ¬Q) and ψ_x(p) := φ_s(x − logit p), extended by ψ_x(0) = ψ_x(1) = 0; ψ_x is continuous and bounded on [0,1]. By the density-profile hypothesis μ₁ᴺ(J) → ∫_J ρ for every interval J (the removed edge scenes have mass O(1/N)); since the limit is absolutely continuous, convergence on intervals implies weak convergence on [0,1] (approximate a continuous function uniformly by step functions on intervals). Thus F₁ᴺ(x) → ∫₀¹ ψ_x(p) ρ(p) dp = ∫ φ_s(x − ℓ) h(ℓ) ρ̃(ℓ) dℓ = F₁(x) (substitute p = 1/(1+e^{−ℓ}), dp = h dℓ). The total masses converge (∫F₁ᴺ = μ₁ᴺ([0,1]) → ∫ρ = ∫F₁), so Scheffé's lemma gives F₁ᴺ → F₁ in L¹; same for F₀. Finally |min(u,v) − min(u′,v′)| ≤ |u−u′| + |v−v′| gives ∫min(F₁ᴺ,F₀ᴺ) → ∫min(F₁,F₀). ∎

*Remark.* For single-row priors a profile may fail to exist (e.g. thresholds depending on n mod 2); row mixtures over growing windows average such effects, which is the realistic case (set sizes vary). Under the ratio observer the size n is never seen, so the average is the correct target.

**Theorem W2 (vanishing noise) [PROVED IN THIS RUN].** lim_{σ→0} E(ρ; σ) = ∫₀¹ min(ρ, 1−ρ) dp. In particular E(ρ;σ) → 0 iff ρ ∈ {0,1} a.e., and if ρ ≡ 1/2 then E(ρ; σ) = 1/2 for **every** σ > 0.

*Proof.* hρ̃ and h(1−ρ̃) are in L¹(ℝ) and φ_s is an approximate identity, so F_q → hρ̃, h(1−ρ̃) in L¹ as s → 0; apply the Lipschitz property of min and ∫ h min(ρ̃,1−ρ̃) dℓ = ∫₀¹ min(ρ,1−ρ) dp. If ρ ≡ 1/2 then F₁ = F₀ and ∫min(F₁,F₀) = ∫F₁ = 1/2. ∎

**Theorem W3 (boundary law) [PROVED IN THIS RUN].** Let ρ = 1_S where S ⊆ [0,1] is a finite union of intervals whose boundary points inside (0,1) are p₁ < … < p_k (boundary points at 0 or 1 are allowed). Then
 E(1_S; σ) = (2σ/√π) · Σ_{i=1}^k p_i(1 − p_i) + o(σ) (σ → 0).
For a scene density g on (0,1), continuous and positive at the p_i and bounded, the same holds with h = g·p(1−p), i.e. cost Σ g(p_i) p_i(1−p_i).

*Proof.* Write u_i = logit p_i, s = σ√2 and use ∫₀^∞ Φ̄ = 1/√(2π), ∫_ℝ min(Φ(t),Φ(−t)) dt = √(2/π).
Upper bound: take the plug-in rule V(x) = 1[x ∈ logit(S)]. A point ℓ in a component (u_j, u_{j+1}) of the partition is misclassified with probability ≤ Φ̄((ℓ−u_j)/s) + Φ̄((u_{j+1}−ℓ)/s). Summing, error ≤ Σ_i s ∫_ℝ h(u_i + s t) Φ̄(|t|) dt, and by dominated convergence (h bounded, continuous at u_i) this is s·√(2/π)·Σ_i h(u_i) + o(s).
Lower bound: fix δ less than half the minimal gap between the u_i, put m_i(δ) = min_{|ℓ−u_i|≤δ} h. On W_i = [u_i−δ, u_i+δ], with x = u_i + s t and the orientation where S lies to the right of u_i,
 F₁(x) ≥ m_i [Φ(δ/s − t) − Φ(−t)] ≥ m_i [Φ(t) − Φ̄(δ/(2s))] and F₀(x) ≥ m_i [Φ(−t) − Φ̄(δ/(2s))] for |t| ≤ δ/(2s).
Hence ∫_{W_i} min(F₁,F₀) ≥ s m_i ( ∫_{|t|≤δ/(2s)} min(Φ(t),Φ(−t)) dt − (δ/s) Φ̄(δ/(2s)) ) = s m_i (√(2/π) − o(1)). The windows are disjoint, so E ≥ s √(2/π) Σ m_i(δ) − o(s); let δ → 0. With s = σ√2, s√(2/π) = 2σ/√π and h(u_i) = g(p_i) p_i(1−p_i). ∎

**Independent numerical checks** (10, E2/E2b): the convolution-computed E vs the law deviates by < 1.5% for σ ≤ 0.2 (H2 met); the finite-n Bayes accuracy of the *full* two-count observer converges to the ratio-observer limit (most: 0.9581 at N = 200 vs 0.9580 limit at σ = 0.15); *even* → 0.506 at n ∈ [200, 400].

## 3. Corollaries (dissociations) [PROVED IN THIS RUN, from W1–W3 and 04]

**C1 (automata complexity ⟂ Weber verifiability).** *even* (2-state permutation automaton) has asymptotic error 1/2 for every σ > 0; *most* (not FA-recognizable) has asymptotic error σ/(2√π) + o(σ). Any account ranking meanings by automaton size predicts the opposite order.

**C2 (oscillation and monotonicity ⟂ Weber verifiability).**
(i) Q_sq := "a is not a perfect square" is unboundedly oscillating (hence by Väänänen's Thm 8 not definable from monotone quantifiers) but ρ ≡ 1, so its asymptotic error is 0 for every σ.
(ii) Q_alt := right-MON↑ with threshold f(n) = ⌈n/3⌉ for even n and ⌈2n/3⌉ for odd n (Presburger, sw_n ≤ 1). Under P_N = "n uniform on [N, 2N]" it has ρ = 0 on [0,1/3), 1/2 on [1/3,2/3), 1 on [2/3,1]; by W1–W2 (ratio observer) its error tends to 1/6 as σ → 0. A monotone, boundedly oscillating quantifier that is not Weber-robust.
So Weber-robustness is neither implied by nor implies bounded oscillation or monotonicity; the relevant invariant is the density profile.

**C3 (convexity is not predicted).** Uniform g: cost(edge: (0,0.1)∪(0.9,1)) = 0.18 < cost(most) = 0.25 < cost(center: [0.4,0.6]) = 0.48. A non-convex meaning is cheaper than a monotone and a convex one. (E2, P-large: edge 0.975 > most 0.960 > center 0.923 at σ = 0.15.)

**C4 (no ↑/↓ asymmetry).** cost(S) = cost(complement of S); with g symmetric, cost is invariant under p ↦ 1−p. The observed advantage of *at least 3* over *at most 2* (Ramotowska et al. 2026) is outside the model (authors attribute it to zero-target trials).

**C5 (smooth semilinear meanings).** By Lemma A1 (04), every smooth Presburger CQE quantifier has ρ = 1_{[α,1]} (α ∈ [0,1] ∩ ℚ), hence is Weber-robust with cost α(1−α), which vanishes exactly for α ∈ {0,1}: the cardinal / co-cardinal family (*some, at least k, all, all but k*). Proportional ones (*most*: α = 1/2) pay the maximal single-boundary cost under uniform g.

## 4. What is and is not explained

- Explained, *conditionally on* "simple determiners are verified through the approximate number system for large sets" (an interface hypothesis from the ANS literature, not proved here): absence of dense-oscillation determiners (parity, mod k) despite trivial automata — C1/W2.
- Not explained: MON over CONV (C3), ↑ over ↓ (C4), CON and QUANT (built into the observation), order-based meanings (*first 3*) — the model has no position perception.
- Numerals ("exactly 17") are not Weber-verifiable either; they are verified by exact counting. The theory therefore needs a principled line between ANS-verified determiners and counting-verified numerals; we do not supply one.

## 5. Novelty status (honest)

The ingredients are classical (Bayes risk under Gaussian noise; Scheffé; small-noise asymptotics). ANS-based verification of *most* is established (Pietroski, Lidz, Halberda et al.; Deschamps et al. 2015 [ABSTRACT ONLY]); Gierasimczuk et al. 2023 simulate ANS effects on emergent convexity/monotonicity. **What we did not find in the literature we could read:** the density-profile limit theorem, the boundary law as a semantic cost, and the dissociation corollaries C1–C3 (in particular that Weber-robustness is independent of bounded oscillation and of monotonicity). This is "not found", not "proved new".


---

<!-- FILE: 08_COUNTEREXAMPLES_AND_LOWER_BOUNDS.md -->

# 08 — Counterexamples and adversarial checks (brief §6 table, answered)

| Control | Claim tested | Result in this run |
|---|---|---|
| parity / *even* | "finite-state easy ⇒ natural / monotone" | **[COUNTEREXAMPLE]** to automata-complexity accounts: 2-state, DSL size 2 (E6), yet asymptotic Weber error 1/2 (W2, E2b: 0.506 at n∈[200,400]). Also not definable from monotone quantifiers (Väänänen, KNOWN). |
| *most* vs *at least k* | same CON/MON, different resources | *most* non-regular (A2 ⇒ no FA-computable interior boundary); Weber cost 0.25 vs 0 (C5). |
| *exactly k*, *between k,l* | MON vs CONV; lexical vs compositional | *between 3 and 6* is CONV, sw ≤ 2; under Weber/subitizing s = 4 it is the only small-set condition below ceiling except *even* (E2 P-small). Lexicalization question left open (06). |
| *only*, reverse-proportional *many* | true CON counterexample or category issue? | B3: for *only*/*not only* the learnability difference must come from role asymmetry; we take no position on the category of *only*. Westerståhl-*many* not modelled. |
| *first k*, *last k* | QUANT excluded by the hypothesis space? | Not representable in Ω₂/W model; explicitly outside §07. Ramotowska et al.: QUANT effect not robust after strategy control. |
| cheap override (agree up to N, flip beyond) | finite identification to all sizes | B2(i): exists inside every universal-defined class, including FO/Presburger members; MON gives no protection. |
| giving the correct A/B structure | circularity | All CON statements are in Ω₄ (B3, E5). §07 explicitly **assumes** CON+QUANT via the observation and claims nothing about them. |
| DSL changes | description length depends on primitives | With the *mod 2* primitive *even* has size 2 (E6); without it *even* is not expressible at any size (a quantifier-free Boolean combination of linear (in)equalities restricted to the line b = 0 is a finite union of intervals; parity is not). MDL rankings are primitive-dependent (06.3). [argument, not a run] |
| non-universal meanings useful in the environment | overgeneralization from distribution | E5: under our reconstruction of the 2026 CON item distribution, the base rate alone favours *not only* for the first 3 examples. W3: boundary costs scale with the scene density g(p); a world rich in balanced scenes penalizes *most* more. |
| monotone but not Weber-robust | MON ⇒ naturalness under ANS | **[COUNTEREXAMPLE]** Q_alt (C2(ii)): MON, Presburger, sw ≤ 1, error → 1/6 for every σ (E2c: 0.166 at N=200). |
| unboundedly oscillating but Weber-robust | oscillation ⇒ unnatural under ANS | **[COUNTEREXAMPLE]** "a not a perfect square": ρ ≡ 1, error → 0. |
| convex vs non-convex under ANS | Weber ⇒ convexity | **[COUNTEREXAMPLE]** edge (non-convex) beats center (convex) and *most* (monotone): C3, E2. |

Finite checks vs proofs: every row marked [COUNTEREXAMPLE] above is either an exact construction (proved in 05/07) or a theorem-backed numerical illustration; no finite computation was promoted to an all-n theorem.


---

<!-- FILE: 09_EXPERIMENT_PREREGISTRATION.md -->

# 09 — Pre-registration of computational experiments (committed before any code was run)

Committed: 2026-12-05, before `code/` contained any experiment script. Anything changed after the first run is marked **[EXPLORATORY]** in 10.

General: Python 3.13, numpy/scipy only (versions logged by the scripts), seeds fixed (20261205 + k), exact enumeration where feasible, Monte Carlo only where stated with N_MC and standard errors reported.

## E1 — Enumeration of row patterns (Ω₂, CQE layer; says nothing about CON/QUANT/EXT)
For n = 0..14: number of rows (truth vectors over a = 0..n) that are right-MON↑, right-MON↓, CONV (0*1*0*), non-convex; distribution of sw_n. Constants included and excluded separately; n = 0 row has 2 patterns (reported). Purpose: baseline counts only — **not** a learnability theory.

## E2 — Weber-noise verification (S2-W)
Model W(σ, s): a count k ≤ s is perceived exactly (subitizing range s ∈ {0, 4}); k = 0 is always perceived exactly ("none present"); a count k > s is perceived as log k̂ = log k + σZ, Z ~ N(0,1), independently for the two counts a = |A∩B| and b = |A\B| (CQE layer) — in E5 also for c = |B\A|. The verifier is the Bayes-optimal rule given the scene prior. σ ∈ {0.10, 0.15, 0.20, 0.30}.

Scene priors: (P-small) n uniform on 1..8, a uniform on 0..n (2026-like, one shape type); (P-large) n uniform on 20..40, a uniform on 0..n.

Quantifiers (CQE, defined on (a,b), n = a+b):
some (a≥1), all (b=0), no (a=0), not-all (b≥1), at-least-3, at-most-2, between-3-and-6, even (a even), most (a>b), at-least-half (2a≥n), edge (10a<n or 10a>9n), center (2n ≤ 5a ≤ 3n i.e. 40–60%), third (3a ≥ n), two-thirds (3a ≥ 2n).

Pre-registered predictions (from the analytic results to be proved in 07; stated now):
- **H1** (oscillation law): under P-large, Bayes accuracy of *even* ≤ 0.5 + 0.05 for all σ ≥ 0.10 and s ≤ 4.
- **H2** (boundary law): under the continuum limit (p uniform on (0,1), observation logit p + N(0, 2σ²)), the Bayes error of a profile with boundaries p_i equals (2σ/√π)·Σ p_i(1−p_i) + o(σ); numerically the relative deviation at σ = 0.05 is < 15% for most, third, center, edge.
- **H3** (dissociation, primary): under P-large, accuracy(edge) > accuracy(center) for every σ in the grid. Under the same DSL, MDL(edge) ≥ MDL(center) (E6), i.e. MDL and convexity predict the opposite ordering or a tie.
- **H4** (descriptive only, n.s. expected): under P-small with s ∈ {0,4}, rank order of {at-least-3, at-most-2, between-3-6, even} by Weber accuracy; Spearman ρ with the reported 2026 test accuracies (81, 67, 67, 58.2) reported without significance claims (4 points).

## E3 — Extrapolation horizon (S2[≤N], Ω₂)
For recognizable Q ⊆ ℕ² whose syntactic image lies in C_{t,p} × C_{t,p} (C_{t,p} = cyclic monoid with index t, period p), brute-force all such Q for (t,p) ∈ {(0,1),(1,1),(0,2),(1,2),(2,1)}: (i) agreement on the box [0, t+p)² implies agreement on [0,40)²; (ii) minimal N such that agreement on all (a,b) with a+b ≤ N implies agreement on [0,40)² over the whole class; compare with bound 2(t+p)−2. Plus explicit monotone pairs with arbitrarily large horizon.

## E4 — Text (positive-data) sanity checks
Finite truncations (rows n ≤ 30) of the constructions in Thm B1: (i) for random finite T ⊆ most, construct smooth Presburger Q′ with T ⊆ Q′ ⊊ most and verify smoothness on the truncation; (ii) Dickson-basis tell-tales for random persistent sets.

## E5 — Converse symmetry for CON (Ω₄ layer, S2)
Learner: Bayesian with uniform prior over a fixed hypothesis family H₄ of 1- and 2-literal Boolean formulas over atoms {x ≥ 1, x = 0, x ≥ y : x,y ∈ {a,b,c}} (H₄ is closed under the role swap b ↔ c). Targets: not-all (b ≥ 1), not-only (c ≥ 1). Scene priors: (σ-symmetric) a,b,c iid uniform 0..4; (2026-CON-like) two shape types ≤ 4 each and at least one A∩B element present (our reconstruction of the reported constraint; exact generator unknown). Metric: posterior-predictive accuracy after k = 1..20 samples (N_MC = 4000). Prediction **H5**: identical curves (up to MC error) under the symmetric prior; a difference may appear only under an asymmetric prior. (This illustrates a trivial equivariance theorem; it is not evidence about humans.)

## E6 — Description length in a fixed DSL (our DSL, not van de Pol et al.'s grammar)
Primitives: a, b, n (=a+b), integer constants 0..10, +, ×-by-constant, ≥, =, mod-2, ¬, ∧, ∨. Size = number of nodes. Exhaustive search up to size 11 over expressions; minimal size per target in E2's list (or "> 11"). Report alongside E2 accuracies; **primary use: H3's MDL clause** and a table of where MDL and Weber accuracy disagree.

## Stopping rules
All enumerations are exact and finite; Monte Carlo sizes fixed above; no hyper-parameter tuning against the 2026 numbers.


---

<!-- FILE: 10_EXPERIMENT_RESULTS.md -->

# 10 — Experiment results (against the pre-registration in 09)

Environment: Python 3.13.18, numpy 2.5.3, scipy 1.18.1, 2 CPUs. Seeds as in scripts. Raw outputs: `results/*.json`.

## E1 (row-pattern counts) — baseline only
Rows over a = 0..n: #right-MON↑ = n+2 (incl. 2 constants), #CONV = 1 + (n+1)(n+2)/2, all = 2^{n+1}. n = 8: 10 / 46 / 512; n = 14: 16 / 121 / 32768. Fixed-n VC dimensions [KNOWN]: thresholds 1, intervals 2, arbitrary rows n+1. Status: as pre-registered; no theoretical weight.

## E2 (Weber verification)
Bayes accuracy (selected; full table in results/e2_results.json):

| | at-least-3 | at-most-2 | between-3-6 | even | most | third | edge | center |
|---|---|---|---|---|---|---|---|---|
| P-small, s=0, σ=.15 | .975 | .975 | .953 | .855 | .982 | .984 | 1.000 | .965 |
| P-small, s=4, σ=.15 | 1.000 | 1.000 | .979 | .952 | 1.000 | 1.000 | 1.000 | 1.000 |
| P-large, s=0, σ=.15 | .994 | .994 | .970 | .565 | .960 | .965 | .975 | .923 |
| P-large, s=4, σ=.15 | 1.000 | 1.000 | .976 | .598 | .960 | .965 | .986 | .923 |

- **H1 — NOT MET as pre-registered.** Under P-large (n ≤ 40) *even* reached 0.538–0.609 (threshold was ≤ 0.55 for all σ, s). Finite-size effect near the edges/subitizing range. [EXPLORATORY] E2b (n uniform on [N,2N]): 0.634 (N=10) → 0.565 → 0.526 → 0.513 → 0.506 (N=200), s = 0, σ = .15 — consistent with W2's limit 1/2, but H1's finite-n threshold was wrong.
- **H2 — MET.** Continuum Bayes error vs boundary law: relative deviation 0.01%–1.4% for σ ∈ {.02,.05,.10,.20} (most, third, center, edge).
- **H3 — Weber clause MET, MDL clause NOT MET.** edge > center for every σ under P-large (e.g. .975 vs .923 at σ = .15). But in our DSL MDL(edge) = 12 < MDL(center) ≥ 14 (exhaustive to size 13; sizes 14–15 partially pruned) — MDL ranks the pair the same way as Weber. **The edge/center pair therefore does not discriminate Weber from MDL.** The discriminating contrasts are instead *even* (MDL 2, the simplest non-trivial target; Weber worst) and boundary location among single-boundary proportional quantifiers (11).
- **H4 (descriptive).** Weber order at-least-3 = at-most-2 > between > even for all σ and s ∈ {0,4}; Spearman ρ = 0.833 with the reported 2026 accuracies (81, 67, 67, 58.2); 4 points, no inference. Mismatch: Weber predicts no ↑/↓ difference (observed β = 0.85).
- [EXPLORATORY] E2c: Q_alt (MON, Presburger) full-observer error 0.156 → 0.166 (N = 20 → 200), ratio-continuum 0.1667 for σ ∈ {.15,.05,.01}: confirms C2(ii).

## E3 (extrapolation horizon) — MET
Brute force over all quantifiers recognized through C_{t,p}² for (t,p) ∈ {(0,1),(1,1),(0,2),(1,2),(2,1)}: distinct on the box ⇒ distinct (all cases); worst first-difference size = 2(t+p) − 2 exactly (0,2,2,4,4). Monotone subclasses: worst 0,2,1,3,4. Explicit: *at least 25* vs *at least 26* first differ at size 25; *even* vs *odd* at size 0.

## E4 (text tell-tales) — MET after a harness fix
First run reported 91/200 and 172/200 because sampled T sometimes touched the last truncated row (no fresh row available) — a test-harness artefact, not a counterexample. [Harness fix after first run] sample T from rows ≤ 20: 200/200 for all three constructions (most, persistent basis learner, *some* in the smooth class).

## E5 (converse symmetry) — MET after a bug fix
First run showed a spurious asymmetry under the symmetric prior (0.468 vs 0.564 at k = 0): float rounding at exact ties w·h = 1/2 broke the τ-symmetry of tie-breaking. [Bug fix after first run] exact integer majority vote. Rerun (N_MC = 2000; pre-registration said 4000 — reduced for time, recorded here): symmetric prior: not-all vs not-only 0.814/0.808 (k=0), 0.929/0.928 (k=8), 0.976/0.978 (k=20) — equal within MC/test-set error (~0.01). 2026-like asymmetric prior (our reconstruction): 0.473/0.814 (k=0), 0.973/0.946 (k=8), 1.000/0.993 (k=20).

## E6 (DSL description length) — completed with pruning
Minimal sizes on the domain a+b ≤ 24: some 3, all 3, no 3, not-all 3, at-least-3 3, at-most-2 3, between-3-6 7, **even 2**, most 4, at-least-half 3, third 5, two-thirds 5, edge 12, center > 13 (exhaustive to 13; and/or products at sizes 14–15 partly skipped, so ">15 (or pruned)" in the JSON means "not found ≤ 15 under pruning"). Runtime ≈ 20 min.

## Deviations from 09 (all listed)
1. H1 threshold failed; asymptotic check E2b added (exploratory).
2. E2c added (exploratory) for C2(ii).
3. E4 harness fix; E5 tie-breaking bug fix and N_MC 4000 → 2000.
4. E6 and/or products pruned at sizes 14–15 (combinatorial cap 4·10⁶ pairs).


---

<!-- FILE: 11_EMPIRICAL_EVIDENCE_AND_PREDICTIONS.md -->

# 11 — Empirical connection and falsifiable predictions

## 日本語要約
新しい人間データは収集していない（設計のみ）。2026 年 Cognition 論文の公開データは OSF にあるが、この環境からは取得不能で、**再解析は未実施**。以下の予測表は「ウェーバー境界法則」と「MDL（我々の DSL）」と「凸性・単調性の普遍性」とで結果が分かれる対照だけを残した（前登録した edge/center 対は MDL と同方向だったため識別対照から外した）。

## 1. What existing data say about the new theory (reported values only)
- Ramotowska et al. 2026: ordering at-least-3 > {at-most-2, between} > even (n.s. between vs even). Weber (with or without subitizing) reproduces at-least-3 ≥ between ≥ even, but predicts at-least-3 = at-most-2; the ↑/↓ gap is unexplained by W (the authors' zero-target explanation is compatible, outside our model). Small sets (≤ 8) make all quantities near-exactly perceivable, so these data are weak tests of W.
- Knowlton et al.: CON effect vanishes in the verb frame — consistent with B3 (role asymmetry is required).
- Spenader & de Villiers: no adult CON advantage for *not all / not only* — consistent with B3 under symmetric presentation; inconsistent with intrinsic-learnability accounts.

## 2. Discriminating prediction table (design only; no data collected)

Paradigm: novel determiner *gleeb*, true/false feedback learning as in Ramotowska et al. 2026, but **large displays (n = 20–40), brief presentation (≤ 500 ms) to force approximate numerosity**, a = |A∩B| sampled so that the proportion p is uniform; test on new n in the same range and on unseen n = 60–80.

| Contrast (gleeb meaning) | Weber boundary law (07) | MDL (our DSL, 10/E6) | MON/CONV universals |
|---|---|---|---|
| P1: "at least 10%" vs "more than half" | 10% easier: cost 0.09 vs 0.25 | half simpler (size 3–4 vs ≈ 5 by a hand-written expression; not computed in E6) | tie (both MON) |
| P2: "even number" vs "between 40% and 60%" | even near chance (asymptotically 1/2) vs center ~.92 | even simpler (2 vs ≥ 14) | center (CONV) favoured |
| P3: "fewer than 10% or more than 90%" vs "more than half" | edge easier (0.18 vs 0.25) | most simpler (4 vs 12) | most favoured (MON vs non-CONV) |
| P4: "Q_alt" (threshold 1/3 or 2/3 by parity of n) vs "more than a third" | Q_alt error ≥ 1/6 at any σ | Q_alt longer | tie (both MON) |
| P5: unseen sizes 60–80 after training 20–40 | proportional meanings transfer; cardinal "at least 25" transfers only if the boundary is learned as a count | — | — |

Each row is a minimal pair in which at least two of the three theories disagree. P3 is the sharpest test of "Weber explains convexity" (it predicts it does **not**). Ethics: a human study would need IRB approval and informed consent; no participant contact was made.

## 3. Status
"Experiment plan only" for all of §2. No independent verification of W on human data was possible in this round.


---

<!-- FILE: 12_CANDIDATE_COMPARISON.md -->

# 12 — Candidate comparison (A–E) and scores

Scoring rubric of the brief (30 / 25 / 20 / 15 / 10). Three scores: (i) what was proved/verified in this run; (ii) if the next flagship statement and its empirical test succeeded; (iii) justification for investing the next round. These are judgements, not probabilities.

| Route | Outcome this round | (i) | (ii) | (iii) |
|---|---|---|---|---|
| A algebraic hierarchy | Lemmas A1, A2 proved (likely folklore); no separation without assuming MON. [FAILED ROUTE as flagship] | 26 (5/3/7/2/9) | 45 | 15 |
| B learnability | B1 (text learnability favours persistence, not MON/smoothness), B2 (horizon = monoid size), B3 (converse symmetry ⇒ CON needs role asymmetry). Elementary but clean necessity results. | 38 (10/7/6/6/9) | 55 | 30 |
| C composition | Reduced to Väänänen 1997 Thm 8 and MDL-type arguments. [FAILED ROUTE] | 16 (3/2/3/0/8) | 30 | 10 |
| D (Weber) | W1–W3 proved; dissociations C1–C5; numerics agree with theory; one pre-registered discriminating clause failed (MDL agreed with Weber on edge/center). | 47 (12/10/9/8/8) | 63 | 42 |
| E transfer | Not attempted. W needs a Weber-type magnitude scale; colour hue / spatial terms do not come with one in the same form; responsive predicates have no magnitude. Transfer is not obvious. | — | — | — |
| **Round overall** | | **45** | **63** | **40** |

Basis for (i) of D: contributes a genuinely independent constraint (Weber noise, well-established psychophysics) that explains one non-trivial gap — dense-oscillation meanings (parity) are absent despite minimal automata and minimal description length — and gives an explicit cost law; but it explains neither MON over CONV, nor ↑/↓, nor CON/QUANT, and its explanation of parity is conditional on an interface hypothesis (simple determiners are ANS-verified) that numerals already violate. Mathematics: standard analysis (Scheffé, approximate identity, small-noise asymptotics), correct but not deep.

## Comparison with TCS #1
The TCS #1 manuscript was **not re-read in this session**; the comparison is at the level of its known scope (fixed finite-monoid typing, distributional learning of CFLs; a full-length theory paper under major revision). By every axis the brief lists:
- mathematical depth: this round lower (no new technique; W1–W3 use standard tools; B1–B3 elementary);
- generality: W1–W3 hold for all CQE quantifiers with a density profile — general within that layer, but the layer assumes CON+QUANT+EXT;
- importance of the problem: semantic universals are a central question, arguably broader audience than TCS #1;
- contribution to actual linguistic phenomena: one phenomenon (absence of parity-type determiners), conditional;
- completeness: proofs complete for the stated statements; empirical side is a design only;
- difference from prior work: plausible but "not found", not established.
Overall: **below TCS #1** in depth and completeness; comparable at best as a short note.


---

<!-- FILE: 13_ADVERSARIAL_REVIEW.md -->

# 13 — Adversarial self-review (NOT an independent review)

This review was written by the same agent that produced the work, with the same information. It is not independent in the sense of the brief. Independent elements: only the numerical checks that compute the same quantities by a different method (convolution vs closed form for W3; full two-count Bayes observer vs ratio-observer limit for W1).

## Weaknesses, in order of severity

1. **The parity explanation is conditional on an interface hypothesis.** Parity of a large set is perfectly verifiable by exact counting. W only says it is not ANS-verifiable. If simple determiners may be counting-verified (numerals are), W explains nothing. A referee will say: "you replaced 'parity is unnatural' by 'determiners must be ANS-verified', which is the same claim one level down". Partial answer: the ANS-interface hypothesis has independent support for *most* (Lidz, Pietroski, Halberda; Deschamps et al. 2015), but not as a constraint on *possible* determiners.
2. **The CQE layer is assumed by the observation.** W cannot speak to CON, QUANT, EXT. The headline "Weber explains X" must never be read as covering those.
3. **Scene prior dependence.** Boundary costs scale with g(p). With natural scene statistics skewed toward small proportions, the ranking of *most* vs *at least 10%* can change. We used uniform g; no ecological estimate of g was attempted.
4. **Novelty is "not found", not "established".** Literature was read through an automated extractor; key originals (Tiede 1999, van Benthem 1986, Westerståhl 1984, Hunter & Lidz 2013, Pietroski et al. 2009, Odic et al.) were not opened. Psychophysics papers may contain the boundary law under another name (it is the standard expected error of a thresholded noisy log-ratio).
5. **B1–B3 are elementary.** Their value is as dissociations; a referee may call B2 and B3 obvious. B1(iii) relies on closure hypotheses ("column-tail cuts") that are natural for FO/Presburger classes but are hypotheses.
6. **Pre-registration partly failed.** H1 (finite-n threshold) failed; H3's MDL clause failed, removing the edge/center pair as a discriminating test; two harness/bug fixes were needed (recorded in 10).
7. **E6 is our DSL**, pruned at sizes 14–15; MDL claims for *center* are lower bounds (≥ 14).
8. **No human data re-analysis.** OSF data could not be reached from the workspace; all 2026 numbers are reported values (two extraction passes).
9. **Ratio observer.** W1 is proved for the ratio observer; for the full two-count observer we only have numerics showing the same limit.
10. **Smooth ⇒ MON.** A1/C5 assume smoothness, which already contains MON; C5 is a classification within the universal class, not an explanation of it.

## Checks performed
- Every theorem's proof was re-read against its statement once (self-check); one error was found and fixed (A1: intercepts β_r are rational, not integers — *most* has β = 1/2 on odd rows).
- W1's statement was corrected to row-mixture priors after noticing that Q_alt has no single-row density profile.
- An overstated table entry (08, *even* without mod-2 "unattainable" attributed to E6) was corrected to an argument.


---

<!-- FILE: 14_FINAL_DECISION.md -->

# 14 — Final decision

## **NO-GO** (as a flagship of TCS #1 depth) — scores (i) 45 / (ii) 63 / (iii) 40

### Why not GO
GO requires a general proposition that is not a direct consequence of known semantic-automata / MDL / information-theoretic / cultural-transmission results, with an independently motivated condition that explains natural-language phenomena, plus a discriminating, feasible prediction. We have: an independently motivated condition (Weber noise) and a correct general limit theorem (W1–W3) — but (a) its mathematics is a direct application of standard decision theory under Gaussian noise, (b) it explains exactly one phenomenon (absence of dense-oscillation determiners) and only under an interface hypothesis that numerals already violate, (c) it predicts *against* convexity and is silent on CON/QUANT/↑↓, and (d) its discriminating predictions (P1, P2, P4 in 11) need new human experiments that we cannot run.

### Why not conditional GO
The unresolved core is not one or two mathematical propositions: what remains open is empirical (do learners/verifiers track the boundary law rather than description length?) and conceptual (which meanings are ANS-verified). No next proposition was identified whose proof would change the verdict.

### What is kept (assets)
1. W1–W3 + C1–C5 (07): a self-contained short-note candidate, "Weber verifiability of generalized quantifiers: density profiles and a boundary law", with the dissociation that Weber-robustness is independent of automaton size, bounded oscillation and monotonicity.
2. B1 (05): positive-data learnability favours persistence, not the universals — a clean negative result for learnability accounts in the Gold paradigm.
3. B3 (05): converse symmetry — any CON learning advantage requires a role asymmetry; consistent with Knowlton et al. (verb frame) and interface accounts.
4. Reproducible code and a pre-registered experiment design (09, 11).

### Explained / assumed / not explained
- Explained (conditional): absence of parity-type simple determiners (W2 + ANS-interface hypothesis); among smooth semilinear meanings, cardinal/co-cardinal ones are Weber-free (C5).
- Assumed: CON, QUANT, EXT (in W); MON (in A1/C5).
- Not explained: MON over CONV; ↑ over ↓; CON (only shown to require role asymmetry); QUANT; lexicalization of simple vs complex determiners.
- Learnability: B1 shows Gold-text learnability points to persistence, not to the universals; B2 shows small-set extrapolation depends on monoid size, not universals.


---

<!-- FILE: 15_NEXT_PROMPT_OR_FREEZE.md -->

# 15 — Freeze record and restart conditions

**Status: FROZEN after Round 1 (2026-12-05).** No next-round prompt is generated.

## Freeze reasons
See 14. In one line: the only independently motivated mechanism found (Weber noise) explains one gap (parity) conditionally and predicts against convexity; the learnability routes yield necessity results, not explanations; Route A reduces to known semantic-automata theory.

## Restart conditions (any one suffices)
1. **Data.** Trial-level data of Ramotowska et al. 2026 (OSF gv25w) become reachable, and a pre-registered re-analysis shows that errors depend on log-ratio distance to the boundary (W) beyond what DSL length predicts — in particular for *even* vs *between 3 and 6*.
2. **Experiment.** A collaborator with ethics approval can run P1–P3 of 11 (large brief displays). A positive result on P1 (boundary location effect at matched MON) would upgrade D to conditional GO.
3. **Mathematics.** A version of W in the raw-scene layer Ω_raw (noisy numerosity of all Venn regions, plus position noise for order-based meanings) that **derives** a preference for CON or for MON over CONV without assuming them. If found, this is the flagship candidate; the most dangerous counterexample is C3 (edge-located non-convex profiles are cheaper than convex ones under uniform g).

## If restarted under condition 3: the single next proposition to attack
*Let a type ⟨1,1⟩ quantifier be verified from Weber-noisy numerosities of A∩B, A\B, B\A and M\(A∪B), with scene statistics in which |B\A| and |M\(A∪B)| are scale-free (context-dependent, unbounded). Characterize the quantifiers whose asymptotic Bayes error vanishes as σ → 0.* Conjecture: exactly those with a density profile in the (a,b)-ratio that is {0,1}-valued — i.e. CON would follow from scale-freeness of the context sets. First step: compute E for the non-conservative "|A∩B| > |B\A|" under a scale-free prior on c and check whether its error stays bounded away from 0. Risk: a ratio comparison between A∩B and B\A is just as Weber-robust as one between A∩B and A\B, so the conjecture may be false; then CON is confirmed to be outside any Weber account.


---

<!-- FILE: code/README.md -->

# Code — Project #2 Semantic Universals Round 1

Requirements: Python ≥ 3.11, numpy, scipy (tested: Python 3.13.18, numpy 2.5.3, scipy 1.18.1). No network access needed; no external data.

| Script | Experiment (09) | Output | Runtime (2 CPUs) |
|---|---|---|---|
| quantifiers.py | definitions (CQE layer) | — | — |
| e1_e3_e4.py | E1 row counts, E3 extrapolation horizon, E4 tell-tales | results/e1_e3_e4.json | ~1 s |
| e2_weber.py | E2 Weber Bayes accuracy + H2 continuum check | results/e2_results.json | ~30 s |
| e2b_asymptotic.py | E2b [exploratory] growing set sizes | results/e2b_asymptotic.json | ~15 s |
| e2c_alt.py | E2c [exploratory] monotone non-robust Q_alt | results/e2c_alt.json | ~20 s |
| e5_converse.py | E5 converse symmetry (arg 2 = N_MC, used 2000) | results/e5_converse.json | ~1 min |
| e6_mdl.py | E6 DSL minimal description length | results/e6_mdl.json | ~20 min |
| rerun_all.sh | re-runs everything into results_rerun/ and byte-compares | results_rerun_log.txt | ~25 min |

Run from this directory: `python3 e2_weber.py ../results/e2_results.json` etc., or `./rerun_all.sh`.

## Restoring the work from the bundle
The bundle is **incremental**: it requires commit 04b687c40cabd6afaed7520426af65a8aa0ff37d (origin/main at the start of this round).
```
git clone https://github.com/growupkuriyama-hub/Papers restored   # or any clone containing 04b687c
cd restored
git bundle verify ../project2_semantic_universals_round1.bundle
git fetch ../project2_semantic_universals_round1.bundle project2/semantic-universals-research:project2/semantic-universals-research
git checkout project2/semantic-universals-research
cd research/project2-semantic-universals/round1/code && ./rerun_all.sh
```
Without network access, the folder `research/project2-semantic-universals/round1/` inside the ZIP is self-contained (documents, code, results).
