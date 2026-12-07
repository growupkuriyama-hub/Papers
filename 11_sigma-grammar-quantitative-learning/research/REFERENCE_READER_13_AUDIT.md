# Primary-source audit of Reference Reader 13 (2026-12-07)

Baseline: Paper 11 at main `3ac8f58829e0ed6209a9311246bc3fb72221960e`.
The private reader supplied publication-layout pages for six sources and
author/preprint pages for two. The locators below use the original numbers
for publication-layout papers and theorem/section identifiers for the
author/preprint texts. No source PDFs are redistributed here.

| Source and locator checked | What the source already establishes | Consequence for Paper 11 |
|---|---|---|
| [Kasprzik–Yoshinaka (2011)](https://doi.org/10.1007/978-3-642-24412-4_31), §§2, 3.1–3.3, pp. 401–411; Lemma 3; Algorithm 1; Lemmas 4–5 and Theorem 1, pp. 407–408 | Ranked stubs and environments with a single occurrence of the substitution marker; polynomial extraction at fixed rank; positive-only identification under substitutability, using one observation per production of their normalized grammar and minimum witnesses; the separate finite-environment algorithm uses membership queries. | Cite the positive-only construction as a direct predecessor, not merely a generic distributional adaptation. Number of observations and update time in the observed input size do not bound its total required size in the supplied grammar and its ordinary thickness. Neither the observer-induced local-group condition nor the equal-observer evidence separation is a consequence of the cited results. Do not transfer their polynomial extraction theorem to all of our templates without checking conventions. |
| [Clark–Kanazawa–Kobele–Yoshinaka (2016)](https://makotokanazawa.ws.hosei.ac.jp/publications/fi_submission_revised.pdf), author text, §2.2.4 and Theorem 2.14; §3 and Theorems 3.5, 3.18 | Learning results for parallel RTGs and uniformly copying IO-CFTGs in the finite-kernel/context settings; polynomial update time in input size and cardinality bounds for their weak locking and locking extensions. The locking definition in §2.2.4 is syntactic and refers to the oracle for the target. | Credit the locking and efficiency analysis; do not compare the models as though the oracle, hypothesis stabilization criteria, or quantifiers were identical. The Paper 11 lower bound is on an example's size under semantic locking, not on update time or on the number of examples. |
| Fernau (2007), §2 Remark 2.1 (p. 355), §4 Theorem 4.5 (p. 360), §5 Theorem 5.1 (p. 362), §6 Remark 6.6 (p. 366) | Shared-context characterization relative to a distinguishing function; canonical automaton telltales using shortest states and accepting contexts; characteristic samples for the least-language inference scheme. Leaves are distinguished literally in the presentation used there. | Do not claim a new rank-zero membership criterion or telltale scheme. The three height-one trees in the updated §3 give a strict distinction if distinct leaves have the same value for our observer. Paper 11 uses a supplied grammar and extends the question to context sorts; it does not assume a bound on canonical automaton size. |
| López–Sempere–García (2004), §III, p. 1660 (visually checked because text extraction omitted formula characters), Lemmas 3.1–3.2 and Theorems 3.3–3.4 | Reset freedom plus a single final state in the zero-reversible case; shared-context/residual characterization under equality of depth-k root truncations for k-reversibility. | Credit the existing regular-tree criterion. Our sufficient (D)/(R) criterion is the untyped argument, not a new proof of the depth-k characterization and not a method for proving higher-sort substitution. |
| Sakakibara (1992), §4, Proposition 16 (pp. 47–48) and Theorem 17 (p. 48); efficiency discussion p. 49 | Characteristic samples for reversible skeletal automata from minimum trees, minimum accepting contexts and per-transition observations; identification in the limit. | Attribute the rank-zero recipe and the reversibility principle. The grammar/thickness parameters and the higher-sort obstruction of Paper 11 are separate. |
| Yoshinaka–Kanazawa (2011), §§3, 5.1–5.2; Lemma 6 and Corollary 3, pp. 263–264 | Reconstruction with typed linear lambda terms for substitutable second-order abstract categorial grammars; one observation per lexical entry in their sufficient set. Their FKP variant additionally uses membership queries. | Paper 11 is not claiming typed reconstruction itself. The higher-order object types of that paper and the canonical term functions on a finite observer here are different. |
| [Fleischer–Jack (2020)](https://arxiv.org/abs/1811.00060), arXiv v2, §§3–5, including Theorems 3.3 and 5.1 | Generator-input complexity and graph methods for various transformation-semigroup properties, including deciding whether the entire semigroup is a group. | Whole-semigroup group recognition is not the local-monoid condition of Paper 11. No priority claim for pair graphs themselves; the application to the evidence bounds is the point. |
| Lohrey–Maneth–Schmidt-Schauß (2012), §3 Example 2 (p. 1654), Theorem 10 and the automata applications in §7 | A linear monadic straight-line grammar already gives a unary chain exponentially larger as a subtree DAG; monadic reduction and automata evaluation on compressed trees. | Credit the known representation gap explicitly. Our claim is that the learning setting *forces* a large example while the whole characteristic sample admits a small description. No efficient learner from compressed inputs is inferred. |

Also checked Yoshinaka's [MoL 2015 paper](https://aclanthology.org/W15-2308/),
§§2, 4, 6.1, 8, especially Lemma 3. The many-sorted framework and witness
count are inherited. The canonical observer lift and the node-size question
should not be attributed to its general discussion of finer signatures.

## Regression checks and scope

- `research/round3/experiments/pair_boundary_check.py`: comparison
  against explicit semigroup closure on all binary two-/three-state tables
  (16 and 19,683 respectively).
- `research/minimal/parser_profiles.py`: repeated-delimiter partial
  transition profiles checked at levels 0 through 4.
- `research/fixed-branching/verify_minimal_evidence.py`: implication
  levels 1–2 including 122,210 complete rank-one incidences at level 2;
  bounded-depth NAND cuts at level 1 for both leaf values.
- `research/fixed-branching/negated_projection.py`: exhaustive cuts at
  levels 1–2, including 191,522 rank-one incidences at level 2.
- `research/fixed-branching/check_sort_two.py`: same-type rank-two
  obstruction reconfirmed for all stated native negative cases.
- These regressions supplement the proofs, not a substitute for them.
  This is a comparison with the inspected sources and not a claim of
  priority across all literature. The three Main Theorem clauses and
  their proofs are unchanged by this source audit. In particular, the
  unary polynomial case still relies on the cited unpublished result,
  and the native branching lower bound is still for parameter bound one.
