# Full-text omission and restoration index

The line ranges below are 1-based and inclusive in the [byte-exact 26-page source](pre-minimal-2026-12-07-597e3f9/main.tex). Each extract is unedited LaTeX, intended for reinsertion or reading with the baseline preamble, not standalone compilation. Full baseline rebuild and safe restoration are in [README.md](README.md). Round 2 and Round 3 research files and audit logs remain in place; former small-carrier and half-overlap material not in the 26-page form is also preserved in [Round 2](../research/round2/), with the latest general proof superseding those searches. Entries marked baseline have not been independently re-audited for submission in this revision. The unpublished isolated-letter comparison is not used or concluded by the revised manuscript.

| File | Old section / lines / labels | Reason | Validation status and dependencies | Potential restoration location |
|---|---|---|---|---|
| [superseded-front-matter.tex](omitted/superseded-front-matter.tex) | Old abstract and Introduction, 34–197; `sec:intro` | Superseded framing, not the new result order | Baseline only; References old theorem inventory | Front matter |
| [signature-and-auxiliary-shortening.tex](omitted/signature-and-auxiliary-shortening.tex) | Standard signatures, 297–328; `ex:signatures` | Examples compressed into model text | Baseline only; Model and typing | Model examples |
| [layers.tex](omitted/layers.tex) | Shortening remarks; congruence / layers, group operations, 436–666; `rem:shorten`, `rem:restricted`, `thm:congruence`, `cor:layered`, `prop:abelian`, `prop:cancellative`, `def:rowgroup`, `prop:rowgroup` | Orthogonal sufficient conditions | Baseline only; Shortening and old auxiliary appendix; some attributions are to Paper 10 | After shortening |
| [learning-supplement.tex](omitted/learning-supplement.tex) | Layer sample corollary, encoding remarks and detour, 855–898; `cor:sample-poly`, `rem:encoding`, `ex:detour` | Layer-dependent corollary and side example; retain the concept of distributional size | Baseline only; Layer criteria and characteristic samples | After characteristic-sample theorem |
| [cfg-mcfg.tex](omitted/cfg-mcfg.tex) | Trees, strings and tuples, 899–1139; `sec:strings`, `lem:emptiness`, `prop:lg-kappa`, `thm:cfg`, `prop:cfg-kappa`, `cor:lg-iff`, `thm:mcfg`, `prop:empty` | Separate specializations; some overlap with Papers 01/02/10 | Baseline only; Old cancellation/auxiliary algebra; preprint comparisons; not a fan-out-two resolution | After general principles |
| [observer-supplement.tex](omitted/observer-supplement.tex) | Unary illustration; exact switch-number automaton, 1345–1402; `cor:nonlifting`, `prop:switch-decision` | Distinct decision task and secondary examples | Baseline only; Lift and marked patterns; automaton argument uses full signature | After pair-graph criterion |
| [unary-short-data.tex](omitted/unary-short-data.tex) | Same semigroup / unary short-data comparison, 1574–1593; unlabelled | Uses unpublished isolated-letter theorem; excluded rather than asserted | Baseline only; Paper 02-v3 isolated-letter result; not self-contained | Only after an independent proof is supplied |
| [limits-and-superseded-back-matter.tex](omitted/limits-and-superseded-back-matter.tex) | Copying/deletion, transfer limits, related work, conclusion, reproducibility and draft disclosure, 1686–1853; `sec:limits`, `ex:copy`, `prop:deletion`, `sec:related`, `sec:conclusion`, `app:aux` | Out-of-scope results or replacement prose | Baseline only; Old signature and specialization sections; old experimental files remain | Later extensions and related work |
| [auxiliary-algebra.tex](omitted/auxiliary-algebra.tex) | Old auxiliary algebra and proofs, 1855–1988; `lem:wordform`, `lem:conjid`, `lem:lgfacts`, `lem:standalone-block` | Rees-coordinate and block replacement arguments not needed; path product proof is inline | Baseline only; Standard semigroup references plus old word/layer notation | Appendix for specializations |
| [bibliography.tex](omitted/bibliography.tex) | Old inline bibliography, 1989–2116; unlabelled | Preserve references that no longer occur | Baseline only; None | Bibliography |
| [original-model-learning-and-lift.tex](omitted/original-model-learning-and-lift.tex) | Original model and shortening proof, 198–435; `sec:model`, `def:signature`, `def:grammar`, `def:size`, `lem:additive`, `def:typing`, `def:thick`, `ex:signatures`, `sec:shorten`, `def:kappa`, `thm:shorten` | Complete previous formulations of the retained results | Baseline only; See full baseline for forward references | Model and shortening |
| [original-learner.tex](omitted/original-learner.tex) | Original typed operator and sample proof, 667–854; `sec:learn`, `def:subst`, `lem:distcong`, `def:operator`, `prop:sound`, `thm:charsample` | Complete previous formulations of the retained results | Baseline only; Model | Characteristic samples |
| [original-lift.tex](omitted/original-lift.tex) | Original lift and dichotomy, 1140–1344; `sec:cftg`, `prop:lift-minimal`, `lem:pattern`, `prop:pair-graph`, `lem:lift-path`, `thm:dichotomy` | Complete previous formulation of minimum-rank and path arguments | Baseline only; Shortening and old conjugation lemma | Observer boundary |
| [original-comb-and-sharing.tex](omitted/original-comb-and-sharing.tex) | Original comb proof, actual evidence and compression, 1403–1685; `sec:comb-evidence`, `thm:comb-evidence`, `prop:compressed-evidence`, `cor:explicit-output` | Complete previous formulation, including all examples/notes between them | Baseline only; Learning section and provenance citations | Separation and compression |

- [TCS candidate at f72637a](tcs-candidate-2026-12-07-f72637a/): restoration point for the complete 27-page English and 25-page Japanese tracked editions; no manuscript cuts in this step.

## 2026-12-08 consolidated TCS candidate

The exact prior English/Japanese manuscript and PDFs live at
[`consolidated-2026-12-08/tcs-before-consolidation/`](consolidated-2026-12-08/tcs-before-consolidation/).
For the former general additive-signature exposition, see its
Sections 2–3. For the rank-zero conjunctive lower bound, individual
transfer corollaries, and the straight-line description section,
see its Sections 6–8. The revised paper retains only the proof tools
used for simple tree grammars, the affine rank-zero upper tool,
and a caveat on sharing contexts.

The [I&C Stage 3 archive](consolidated-2026-12-08/ic-stage3/) retains
both-leaf AND/OR proofs, limitations for subtree DAGs, the nonaffine
frontier, and incomplete high-arity transfers. The
[verified I&C snapshot](consolidated-2026-12-08/ic-verified/) retains
the syntax-labelled graph and rank-zero bound beyond LG. The newly
used cyclic and affine proofs are promoted to the [TCS manuscript appendices](../main.pdf). The separately linked
[previous draft and proof supplement](pre-integral-appendix-2026-12-08/README.md) remain available as historical files.


## 2026-12-08 fixed-typing classification revision

The [complete pre-typing snapshot](pre-typing-classification-2026-12-08/)
at baseline `4b2e6e2ca5547c628806d2b5e5c61eabeb24ebe9` preserves the
original English/Japanese sources, PDFs, appendices, alignment checker and READMEs.
[Parked sources and restoration instructions](../parked/typing-classification-2026-12-08/README.md)
list the source units below. These are historical results, not assertions of the revised article.

| Old material | English baseline lines / labels | Parked source |
|---|---|---|
| Relation to the string case | 172–202; unlabelled paragraph, now replaced by the dedicated fresh-identity embedding | [EN](../parked/typing-classification-2026-12-08/relation-to-strings-en.tex), [JA](../parked/typing-classification-2026-12-08/relation-to-strings-ja.tex) |
| §6 (regular/monadic comparisons, subtree-DAG and context sharing) | 1093–1217; `sec:rankzero`, `cor:rtg-affine`, `prop:rank-zero-dag`, `prop:template-slp`, `cor:dag-separation` | [EN §6–8](../parked/typing-classification-2026-12-08/native-and-sharing-en.tex), [JA §6](../parked/typing-classification-2026-12-08/japanese/06-rank-zero.tex) |
| §7 (tree cuts, negated projection, minimal branching and rank caveat) | 1218–1743; `sec:negated-projection`, `lem:physical-parser`, `def:cuts`, `lem:binary-coding`, `lem:homogeneous-rigidity`, `lem:tag-spacing`, `thm:negated-projection`, `thm:minimal-boundary`, `rem:sort-two` | [EN §6–8](../parked/typing-classification-2026-12-08/native-and-sharing-en.tex), [JA cutting criterion](../parked/typing-classification-2026-12-08/japanese/07a-coding-criterion.tex), [JA boundary](../parked/typing-classification-2026-12-08/japanese/07b-minimal-boundary.tex) |
| §8 (one-permutation and native affine bounds) | 1744–1807; `sec:native-affine`, `thm:cyclic-upper`, `thm:affine-lower`, `tab:affine-roles` | [EN §6–8](../parked/typing-classification-2026-12-08/native-and-sharing-en.tex), [complete JA snapshot](pre-typing-classification-2026-12-08/japanese/) |
| Appendices A and B | `app:cyclic`, `app:affine`, `lem:inflation` | [EN A](../parked/typing-classification-2026-12-08/appendix-cyclic.tex), [EN B](../parked/typing-classification-2026-12-08/appendix-affine.tex), [JA A](../parked/typing-classification-2026-12-08/japanese/appendix-cyclic.tex), [JA B](../parked/typing-classification-2026-12-08/japanese/appendix-affine.tex) |
