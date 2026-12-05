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
