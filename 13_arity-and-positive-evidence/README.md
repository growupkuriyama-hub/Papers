# Typings, Holes and the Length of Positive Evidence

(Title until 19 December 2026: *The Arity of Substitution and the Size of Positive Evidence*.)

Takayuki Kuriyama · Paper 13 · TCS #2 candidate · 15 December 2026 · B+ focused manuscript

[English manuscript](main.pdf) · [English source](main.tex) · [日本語版PDF](japanese/main_JP.pdf) · [日本語版ソース](japanese/main_JP.tex) · [再監査記録](AUDIT.ja.md) · [研究台帳](research/LEDGER.md) · [数学的圧縮の第二段階](research/compression-stage2-2026-12-13.ja.md) · [前哨戦2の吟味と統合](research/pre-astra-integration-2026-12-13.ja.md)

[数学的圧縮と次数8の検証](research/astra-2026-12-13/REPORT.ja.md) · [認知的圧縮の報告](research/cognitive-2026-12-13/REPORT.ja.md) · [第二段階の報告](research/stage2-2026-12-14/REPORT.ja.md) · [第三段階の報告](research/stage3-2026-12-14/REPORT.ja.md) · [Previous proofs](research/archive/stage3-5c28bdc/)

[Proof simplifications and Lean comparison](research/proof-integration-dec14/README.md) · [査読負担削減・第四段階](research/stage4-2026-12-14/REPORT.ja.md) · [Previous manuscript and formalization](https://github.com/growupkuriyama-hub/Papers/tree/a2267353b2f7153a183ca8489af7ed41995b404e/13_arity-and-positive-evidence)

[形式的記述への改訂（2026-12-20）](research/FORMAL-EXPOSITION-2026-12-20.ja.md) · [範囲の整理（2026-12-17）](research/SCOPE-TRIM-2026-12-17.ja.md) · [タイトル・要旨・序論の改稿（2026-12-19）](research/INTRO-REVISION-2026-12-19.ja.md) · [査読負担削減・第五段階](research/stage5-2026-12-14/REPORT.ja.md) · [原典照合と反例](research/stage5-2026-12-14/NOTES.ja.md) · [改訂前の原稿](research/archive/stage5-be3b258/)

## What changes at the second hole

One-hole substitution admits every singleton language. Two cuts of a single example can instead give two interchangeable pairs of constituents. The resulting identities force a length-preserving reduction to a common bounded regular language in every target satisfying the two-hole condition.

**Theorem 2.9** is the entry point. It takes the substitution typing as the test and needs one condition: the words of each transient idempotent type commute. The boundary then applies to characteristic samples, semantic locking, internal distribution representatives and finite subsets forcing inclusion.

**Theorem 2.12** separates the typing used for substitution from the regular tests used to request examples. The existence of uniformly short sentences for each single test already characterizes simultaneous completion of arbitrarily many slots. At one hole the obstruction is a noncommuting fibre of an idempotent that can lose acceptance upon descent. Theorem 2.14 restates the obstruction without semigroups: a test fails the condition exactly when, after fixed outer words, it accepts all products of two blocks of equal length and rejects every product containing a third block of that length, equivalently when a pair of states of its automaton has a separating suffix, a common reset and two loops of equal length. Corollary 2.15 derives independence of the recognizing morphism and a quadratic-time decision. Proposition 2.13 collects the quantitative refinements of both theorems (fixed-rank cardinality and time, exponential growth on failure), which the classification itself does not need.

| Scope | Result |
| --- | --- |
| One hole, CFG | Exact commutative-fibre criterion. Polynomial sample cost in CFG size $|G|$ and rule thickness $T$ on the polynomial side. Fixed-alphabet exponential lower bound otherwise. |
| Independent tests, one hole | The Local period lemma gives degree linear in the number of image sizes. |
| Fixed fan-out at least two, all comparisons through that fan-out | Polynomial evidence for every fixed finite typing, including fan-out two and rank two. Fixed rank gives linear sample cardinality and polynomial update time. |
| No rank bound in the tuple case | A computable operator with polynomial sample cost. Enumerating candidate rules can take exponential time. |
| Two-hole promise alone | Uniform reduction for arbitrary languages. Decidable Boolean emptiness for supplied good MCFG presentations under the promise. |

The manuscript includes the relevant proofs from [Paper 11](../archive/11_sigma-grammar-quantitative-learning/) and [Paper 12](../archive/12_two-hole-distributional-learning/) in the new argument and treats the [TCS #1 word operator](../01_fixed-h-cfg/) directly. Both language editions build independently. This AI-assisted research draft awaits author review and has not been submitted.

**Lean status (15 December 2026).** All 52 numbered mathematical claims of the manuscript at `423ea732` are matched to Lean theorems in [formalization/COVERAGE.md](formalization/COVERAGE.md); the definitions and numbered examples are mapped separately. The final build and axiom audit are recorded in [checkpoint 263](formalization/checkpoints/263-final-bilingual-lean-verification.md). The time bounds and the archived NL-completeness result are proved in the operation and machine models fixed there. The match between the Lean statements and the printed ones was made with AI assistance and has not been independently reviewed. Any later change to the manuscript must be compared with this baseline. The revision of 17 December 2026 ([plan items 1–9](research/SCOPE-TRIM-2026-12-17.ja.md)) renumbered some statements and removed four; [formalization/COVERAGE_STAGE9.md](formalization/COVERAGE_STAGE9.md) records the new numbers. Lean was not re-run for it. The revision of 20 December 2026 ([formal exposition](research/FORMAL-EXPOSITION-2026-12-20.ja.md)) made the central notions of Section 2 numbered definitions and renumbered Section 2 only (Theorem 2.6 → 2.9, Theorem 2.7 → 2.12; table in §3 of that record). No numbered statement changed its text, so the witnesses of [COVERAGE_DEC19](formalization/COVERAGE_DEC19.md) apply under the new numbers. Lean was not re-run.

## How to check the proofs

Section 2.6 lists the three proof routes and splits the proofs of Theorems 2.9 and 2.12 into fourteen modules (Table 2), each with its own statement, inputs and literature. Lemma 2.2 (one context, one class) is used throughout. Section 6.4 assembles the proof of Theorem 2.12 and Section 7.6 that of Theorem 2.9. The central notions are numbered definitions: typed substitutability (2.1), transient idempotents and $\mathrm F_t$ (2.7), evidence (2.8) and regular tests with $\mathrm F_{\mathcal C}$ (2.11); Example 2.10 compares two typings of one semilattice.

- **Several holes:** Lemma 2.2, Theorem 3.5, Lemma 4.2, the moving-powers display (M_A), then Lemmas 4.3–4.4 and the bound (B).
- **One hole:** Lemmas 3.1–3.3 and the bounded-height preparation of Section 4, then Section 5: Crossing, Distinct powers, Sites and Few sites. Few sites contains the comparison argument directly in terms of changes of the original tree; Local period uses it in rank descent. One decomposition supplies the bounded periodic spelling for completion.
- **Lower bounds:** Lemmas 3.3(d) and 6.1–6.4.
- **Learning:** Definition 7.1 and the unnumbered definition of the tuple operator in §7.2, Propositions 7.2, 7.4 and 7.7, Corollary 7.3 and Lemmas 7.5, 7.6 and 7.8. Table 3 lists the operators.

The manuscript has no appendix. Corollary 3.7 (Boolean tests under the two-hole promise) follows from Theorem 3.5 with the closure properties of MCFLs and Parikh's theorem; the classification does not use it. Section 2.6 also says which sections concern words only, CFG parse trees or MCFGs.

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


**B+ packaging (15 December 2026).** [Scope, archived results and restoration instructions](research/BPLUS-PACKAGING.ja.md). The active manuscript retains both classification theorems, two-hole uniform reduction, the learning guarantees, Boolean decidability, effective and intrinsic tests, and the lower bound on uniform degrees for independent tests. The entire pre-B+ source/PDF snapshot, including the complete removed proofs, is stored under [research/archive/pre-bplus-d0a3033](research/archive/pre-bplus-d0a3033/). No research or Lean assets have been discarded. Historical numbering and the old Lean baseline are retained in historical documents, not assertions about current numbering or coverage.


**Diagonal degree 8 removed (15 December 2026).** [Changes and restoration instructions](research/DEGREE8-REMOVAL.ja.md). The diagonal estimate (degree 8) is no longer in the manuscript; the classification proofs are unchanged. The English and Japanese sources before the removal are stored under [research/archive/pre-no-degree8-403e274](research/archive/pre-no-degree8-403e274/).

**Appendix removed (16 December 2026).** [Changes and restoration instructions](research/DEGREE8-REMOVAL.ja.md#追加付録の解消2026-12-16). The corollary on the absence of a uniform degree for independent tests is no longer in the manuscript. The two remaining degree remarks are absorbed into Sections 4 and 5, and `degree.tex` is no longer a source file. The sources before this change are stored under [research/archive/pre-no-radix-bff9ccd](research/archive/pre-no-radix-bff9ccd/).

**Notation and positioning (16 December 2026).** [Collision table and changes](research/NOTATION-POSITIONING-2026-12-16.ja.md). About forty notation collisions were resolved in both editions. The introduction now reads the two-hole side as a quantification of why two-hole substitutability is too strong (Clark and Yoshinaka), and explains the measures. Among the author's own papers only TCS #1 is cited. The bibliography has 26 entries. Statements and proofs are unchanged.

**Stage 8 integration (16 December 2026).** [Review and decisions](research/stage8-claude-review/REVIEW.ja.md). Theorem 2.9 (three blocks and a pair of states) and the quadratic-time decision in Corollary 2.10 were adopted from Astra's Stage 8 branch after an independent check; the earlier proof of Corollary 2.9 through the main theorem and primitive roots was replaced. The other Stage 8 proposals were not adopted.

**Stage 9 consolidation (16 December 2026).** [Report](research/stage9-claude/REPORT.ja.md). Learning now uses one rule-test operator throughout: Lemma 7.7 (enlarged data) turns the ordinary operator into the reduced one, giving Proposition 7.8 at unrestricted rank and Corollary 7.9 at a fixed cap, now with cap max(1, r) instead of max(2, r+fr+f). Corollary 8.1 is reduced to the closure theorems of Seki et al. instead of the run annotations of Section 4. The main classification and all learning guarantees are unchanged. Sources before this change are stored under [research/archive/pre-stage9-4d07d38](research/archive/pre-stage9-4d07d38/).
