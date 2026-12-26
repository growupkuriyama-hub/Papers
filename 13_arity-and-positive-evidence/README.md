# Typings, Holes and the Length of Positive Evidence

(Title until 19 December 2026: *The Arity of Substitution and the Size of Positive Evidence*.)

Takayuki Kuriyama · Paper 13 · TCS #2 candidate · 15 December 2026 · B+ focused manuscript

[English manuscript](main.pdf) · [English source](main.tex) · [日本語版PDF](japanese/main_JP.pdf) · [日本語版ソース](japanese/main_JP.tex) · [再監査記録](AUDIT.ja.md) · [研究台帳](research/LEDGER.md) · [数学的圧縮の第二段階](research/compression-stage2-2026-12-13.ja.md) · [前哨戦2の吟味と統合](research/pre-astra-integration-2026-12-13.ja.md)

[数学的圧縮と次数8の検証](research/astra-2026-12-13/REPORT.ja.md) · [認知的圧縮の報告](research/cognitive-2026-12-13/REPORT.ja.md) · [第二段階の報告](research/stage2-2026-12-14/REPORT.ja.md) · [第三段階の報告](research/stage3-2026-12-14/REPORT.ja.md) · [Previous proofs](research/archive/stage3-5c28bdc/)

[Proof simplifications and Lean comparison](research/proof-integration-dec14/README.md) · [査読負担削減・第四段階](research/stage4-2026-12-14/REPORT.ja.md) · [Previous manuscript and formalization](https://github.com/growupkuriyama-hub/Papers/tree/a2267353b2f7153a183ca8489af7ed41995b404e/13_arity-and-positive-evidence)

[Astra の更新と調整（2026-12-26）](research/astra-update-2026-12-26.ja.md) · [形式的記述への改訂（2026-12-20）](research/FORMAL-EXPOSITION-2026-12-20.ja.md) · [範囲の整理（2026-12-17）](research/SCOPE-TRIM-2026-12-17.ja.md) · [タイトル・要旨・序論の改稿（2026-12-19）](research/INTRO-REVISION-2026-12-19.ja.md) · [査読負担削減・第五段階](research/stage5-2026-12-14/REPORT.ja.md) · [原典照合と反例](research/stage5-2026-12-14/NOTES.ja.md) · [改訂前の原稿](research/archive/stage5-be3b258/)

## What changes at the second hole

One-hole substitution admits every singleton language. Two cuts of a single example can instead give two interchangeable pairs of constituents. The resulting identities force a length-preserving reduction to a common bounded regular language in every target satisfying the two-hole condition.

**Theorem 2.6** gives the boundary for characteristic samples, semantic locking, distribution representatives and finite subsets forcing inclusion. With one hole, the words in each transient idempotent fibre must commute. With two or more holes every fixed typing qualifies.

**For CFGs the operator stays fixed.** Lemma 3.2 proves that binary splits and unrestricted template decomposition at fan-out one give the same language on every finite sample. Proposition 3.9 uses the same word operator for all hole bounds. The stronger promise changes the bound on representative lengths. It requires no extra comparisons in the learner.

**Theorem 2.8** bounds the length of accepted sentences with prescribed types in arbitrarily many slots, under the same condition on the typing and the number of holes. When the condition fails, a single slot already forces exponentially long sentences.

The former extension to regular tests unrelated to the substitution typing (exposed idempotents, the three-block theorem and the quadratic-time DFA decision) was removed on 24 December 2026 and is kept, with both language sources, in [research/regular-tests-2026-12-24/](research/regular-tests-2026-12-24/README.ja.md). Lean statements for it refer to that version.

| Scope | Result |
| --- | --- |
| One hole, CFG | Exact commutative-fibre criterion. Polynomial sample cost in CFG size $|G|$ and rule thickness $T$ on the polynomial side. Fixed-alphabet exponential lower bound otherwise. |
| CFG, two or more holes | Every typing admits polynomial sample cost with linearly many words and polynomial update time at arbitrary rank, using the same word operator as for one hole. |
| Fixed fan-out at least two, all comparisons through that fan-out | Polynomial evidence for every fixed finite typing, including fan-out two and rank two. Fixed rank gives linear sample cardinality and polynomial update time. |
| No rank bound in the tuple case | A computable operator with polynomial sample cost. Enumerating candidate rules can take exponential time. |
| Two-hole promise alone | Uniform reduction to a bounded language, for arbitrary languages. |

The manuscript includes the relevant proofs from [Paper 11](../archive/11_sigma-grammar-quantitative-learning/) and [Paper 12](../archive/12_two-hole-distributional-learning/) in the new argument and treats the [TCS #1 word operator](../01_fixed-h-cfg/) directly. Both language editions build independently. This AI-assisted research draft awaits author review and has not been submitted.

**Section 6 after `f893227`.** The current manuscript has 31 numbered mathematical statements, seven definitions and two examples. The new path count uses a binary subtree exchange. The exponent bound and both main theorems are unchanged.

| At `f893227` | Current | Change |
|---|---|---|
| 6.5 Crossing and 6.7 Few places | 6.6 Counting paths of four edges | One argument for disjoint aligned intervals anywhere in the power. No marked letters or endpoint selection by two scans. |
| 6.6 Repeated cut records | 6.5 | Same statement, including changes on arbitrary sufficiently long slot intervals. |
| 6.8 Short powers | 6.7 | Same bound, using blocks across the entire power. |
| 6.9 Decomposition of a slot | 6.8 | Same statement and proof. |

The current Lemmas 6.5 to 6.7 are verified in Lean by the printed steps ([checkpoint 323](formalization/checkpoints/323-dec25-cut-records-and-paths.md)). The earlier proofs remain available. The finite checks in `checks/replay.py` test the cut-record algebra, forward paths and exchanges of single edge labels. They do not replace the general argument.

**Lean status (25 December 2026).** The 40 numbered entries of the edition `7dc4ad0`, 31 statements, seven definitions and two examples, are matched to Lean in [formalization/COVERAGE_DEC25.md](formalization/COVERAGE_DEC25.md), which also lists what is not covered. This includes the cut records and the four-edge paths of Section 6. The full build, the regression files and the axiom audit are recorded in [checkpoint 323](formalization/checkpoints/323-dec25-cut-records-and-paths.md). The entries outside Section 6 were compared for the edition `e860439` ([checkpoint 322](formalization/checkpoints/322-dec25-section6-verification.md)); since then Section 2 was reordered, prose was shortened and two entries were removed ([record](research/tightening-2026-12-25.ja.md)). In the remaining entries symbols were renamed ([record](research/notation-2026-12-25.ja.md)) and Corollaries 7.5 and 7.6 were shortened. Time bounds count steps of the checked programs. The match between the Lean statements and the printed ones was made by an AI (Claude) and has not been independently reviewed. Any later change to the manuscript must be compared with this baseline. On 26 December the variables for semigroup elements were unified ([record](research/notation-2026-12-26.ja.md)) and several Greek letters were removed ([record](research/notation-2026-12-26b.ja.md)), then remaining letter clashes were resolved ([record](research/notation-2026-12-26c.ja.md)); these steps changed only notation. A further pass moved the language equality of Section 3.1 into Lemma 3.2, replaced the old Corollary 7.6 by Corollary 3.12 and removed Corollary 7.5 ([record](research/referee-check-2026-12-26.ja.md)), so the numbers in Section 3 after Definition 3.1 differ from those in the crosswalk. Lean was not rerun. Earlier editions are recorded in [COVERAGE_DEC24](formalization/COVERAGE_DEC24.md), [COVERAGE_DEC19](formalization/COVERAGE_DEC19.md), [COVERAGE_STAGE9](formalization/COVERAGE_STAGE9.md) and [COVERAGE](formalization/COVERAGE.md).

## How to check the proofs

Section 2 states both main theorems. The learning argument in Section 3 uses short completions from Theorem 2.8. Section 4 isolates minimality and height, then Sections 5 and 6 give the two length arguments. Section 7.4 closes the proof of Theorem 2.8 and Section 7.5 proves necessity in Theorem 2.6.

- **Learning.** Definition 3.1, Lemmas 3.2–3.3 and Propositions 3.4–3.5 give the common construction. Corollary 3.6 bounds names. Proposition 3.9 covers arbitrary CFGs using Lemma 3.8. Propositions 3.7 and 3.10 cover fixed and unrestricted ranks for tuples. Lemma 3.11 gives the common sequential update rule, Section 3.6 assembles the upper bound and Corollary 3.12 gives the update time.
- **Both length proofs.** Lemmas 4.1–4.2 compare total lengths and bound parse height.
- **Two or more holes.** Theorem 5.1 bounds the number of images. Moving powers and Lemmas 5.3–5.4 bound the length in (4).
- **One hole.** Lemmas 6.1–6.3 control transient types. Lemma 6.5 supplies both periodicity and a short change into the minimal ideal. Lemma 6.6 counts paths, Lemma 6.7 bounds the exponent and Lemma 6.8 decomposes a slot.
- **Lower bounds.** Lemma 6.3(b) and Lemmas 7.1–7.4 give the obstructions.

**Verification scope (24 December 2026).** The section changes preserve the TeX labels. The statements added or changed that day, namely the language equality in Section 3.1, Propositions 3.4 and 3.8, Corollary 7.6 and Lemmas 6.1, 6.7, 6.9 and 6.10 ([record](research/minimal-ideal-shortcut-2026-12-24.ja.md)), were checked in Lean on 25 December (see the Lean status above). A follow-up on the same day defined binary CFGs before Lemma 3.7, whose statement now bounds the whole size, and renamed the link rule (L) to (U) as in TCS #1. The replay check compares binary and unrestricted decompositions on every nonempty binary word of length at most six.

## Source layout / 現行 TeX と研究資料の区別

Only the following two independent source sets are used for the current manuscript:

| Edition | Entry point | Included files (relative to its directory) |
| --- | --- | --- |
| English | [main.tex](main.tex) | `classification.tex`, `growth.tex`, `completion.tex`, `period.tex`, `obstruction.tex`, `learning.tex`, `comparison.tex`, `references.tex` |
| Japanese | [japanese/main_JP.tex](japanese/main_JP.tex) | The same eight section filenames, under `japanese/`. |

- [research/archive/](research/archive/): historical manuscript snapshots and unused proof fragments; not part of either current build.
- [research/pre-astra-stage2/PROOF.tex](research/pre-astra-stage2/PROOF.tex): research-only alternative proof, preserved alongside its supporting reports; not an input to the current manuscript.
- `formalization/` and `checks/`: separate Lean and finite-check sources; not TeX manuscript inputs.

現行原稿の編集対象は英語版・日本語版の上記各9ファイルです。旧稿や代替証明は研究履歴として保持し、現行原稿には混ぜません。投稿用ソースを準備するときは対象言語版の9個の TeX を選び、`research/` を同梱する必要はありません。

## Reproduction

Use TeX Live with Latin Modern for English and Noto Serif CJK JP for Japanese. The finite checks require Python 3.10 or later and use the standard library.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
(cd japanese && latexmk -xelatex -interaction=nonstopmode -halt-on-error main_JP.tex)
python3 checks/replay.py > /tmp/paper13-replay.txt
diff -u checks/replay.txt /tmp/paper13-replay.txt
python3 checks/multi.py > /tmp/paper13-multi.txt
diff -u checks/multi.txt /tmp/paper13-multi.txt
python3 checks/period.py > /tmp/paper13-period.txt
diff -u checks/period.txt /tmp/paper13-period.txt
python3 checks/learning.py > /tmp/paper13-learning.txt
diff -u checks/learning.txt /tmp/paper13-learning.txt
python3 -I checks/cuts.py > /tmp/paper13-cuts.txt
diff -u checks/cuts.txt /tmp/paper13-cuts.txt
python3 -I checks/returns.py > /tmp/paper13-returns.txt
diff -u checks/returns.txt /tmp/paper13-returns.txt
python3 -I checks/compression.py > /tmp/paper13-compression.txt
diff -u checks/compression.txt /tmp/paper13-compression.txt
python3 -I research/cognitive-2026-12-13/metrics.py ../01_fixed-h-cfg/main.tex main.tex
```

The Japanese audit records the additional replay of the original two-hole checks. The tests complement the proofs and cover selected finite instances only.


**Stage 6 (15 December 2026).** [Integration report and research index](research/STAGE6-INTEGRATION.ja.md). The TeX now uses a finite-state decomposition instead of a factorization forest, direct rank descent, and a shorter diagonal batching argument. The Lean baseline `423ea732` and all Lean sources are retained; the revised proof routes have not been rechecked in Lean. The intermediate Width lemma is absorbed into One decomposition, so numbering can shift. All research alternatives and independent lower-bound attempts are archived separately.


**Stage 7 (15 December 2026).** [Integration report and research index](research/STAGE7-INTEGRATION.ja.md). Few sites replaces the Returns/Exchange interface and the short-change argument. Appendix B uses Straubing's Theorems 4.3 and 10.2 instead of the sliding-factor morphism calculation. Main conclusions and quantitative bounds are unchanged. The old Lean coverage refers to `423ea732`; neither the Stage 6 nor the Stage 7 proof routes have been rechecked in Lean. Research alternatives remain separate.


**B+ packaging (15 December 2026).** [Scope, archived results and restoration instructions](research/BPLUS-PACKAGING.ja.md). At that stage the manuscript retained both classification theorems, two-hole uniform reduction, the learning guarantees, Boolean decidability, effective and intrinsic tests, and the lower bound on uniform degrees for independent tests. The entire pre-B+ source/PDF snapshot, including the complete removed proofs, is stored under [research/archive/pre-bplus-d0a3033](research/archive/pre-bplus-d0a3033/). No research or Lean assets have been discarded. Historical numbering and the old Lean baseline are retained in historical documents, not assertions about current numbering or coverage.


**Diagonal degree 8 removed (15 December 2026).** [Changes and restoration instructions](research/DEGREE8-REMOVAL.ja.md). The diagonal estimate (degree 8) is no longer in the manuscript; the classification proofs are unchanged. The English and Japanese sources before the removal are stored under [research/archive/pre-no-degree8-403e274](research/archive/pre-no-degree8-403e274/).

**Appendix removed (16 December 2026).** [Changes and restoration instructions](research/DEGREE8-REMOVAL.ja.md#追加付録の解消2026-12-16). The corollary on the absence of a uniform degree for independent tests is no longer in the manuscript. The two remaining degree remarks are absorbed into Sections 4 and 5, and `degree.tex` is no longer a source file. The sources before this change are stored under [research/archive/pre-no-radix-bff9ccd](research/archive/pre-no-radix-bff9ccd/).

**Notation and positioning (16 December 2026).** [Collision table and changes](research/NOTATION-POSITIONING-2026-12-16.ja.md). About forty notation collisions were resolved in both editions. The introduction now reads the two-hole side as a quantification of why two-hole substitutability is too strong (Clark and Yoshinaka), and explains the measures. Among the author's own papers only TCS #1 is cited. The bibliography has 26 entries. Statements and proofs are unchanged.

**Stage 8 integration (16 December 2026).** [Review and decisions](research/stage8-claude-review/REVIEW.ja.md). Theorem 2.9 (three blocks and a pair of states) and the quadratic-time decision in Corollary 2.10 were adopted from Astra's Stage 8 branch after an independent check; the earlier proof of Corollary 2.9 through the main theorem and primitive roots was replaced. The other Stage 8 proposals were not adopted.

**Stage 9 consolidation (16 December 2026).** [Report](research/stage9-claude/REPORT.ja.md). Learning now uses one rule-test operator throughout: Lemma 7.7 (enlarged data) turns the ordinary operator into the reduced one, giving Proposition 7.8 at unrestricted rank and Corollary 7.9 at a fixed cap, now with cap max(1, r) instead of max(2, r+fr+f). Corollary 8.1 is reduced to the closure theorems of Seki et al. instead of the run annotations of Section 4. The main classification and all learning guarantees are unchanged. Sources before this change are stored under [research/archive/pre-stage9-4d07d38](research/archive/pre-stage9-4d07d38/).
