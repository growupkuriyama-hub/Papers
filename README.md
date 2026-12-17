# Papers

Public source repository for Takayuki Kuriyama's research papers.

## Latest TCS #1 revision — **v231 (2026-10-19)**

**[TCS-D-26-00494: current submission files and exact three-file ZIP](01_fixed-h-cfg/README.md)** — revised manuscript, marked PDF, and synchronized response. **Submitted to Editorial Manager on 2026-10-22; under review (sent to reviewers, 2026-10-25).** Historical experiments and older versions are not current.


## TCS #2 candidate · Paper 13 · 2026-12-13

**[The Arity of Substitution and the Size of Positive Evidence](13_arity-and-positive-evidence/)** · [English PDF](13_arity-and-positive-evidence/main.pdf) · [日本語版 PDF](13_arity-and-positive-evidence/japanese/main_JP.pdf) · [再監査](13_arity-and-positive-evidence/AUDIT.ja.md) · [研究台帳](13_arity-and-positive-evidence/research/LEDGER.md)

Paper 13 integrates the one-hole and tuple results of Papers 11 and 12 through an exact classification of regular tests independent of the substitution typing. It is the proposed concluding paper of the finite-typing series. The existing manuscripts and formalizations retain their own histories. Research draft pending author review.

## Archived #2 research — `archive/02-v4-fixed-s-mcfg/` (2026-11-21)

**[`archive/02-v4-fixed-s-mcfg/`](archive/02-v4-fixed-s-mcfg/README.md)** merges the former `02-v2-lg-fanout-boundary/` (now [`v2/`](archive/02-v4-fixed-s-mcfg/v2/)) and `02_fixed-h-mcfg/` (v1, arXiv:2605.11644; now [`v1/`](archive/02-v4-fixed-s-mcfg/v1/)). Its [`main.tex`](archive/02-v4-fixed-s-mcfg/main.tex) is the **research compendium** that contains every result of the fixed-s MCFG line regardless of length ([PDF](archive/02-v4-fixed-s-mcfg/main.pdf), English, 135 pp.). The compendium leaves the fan-out-two boundary `op:fanout-two` open ([historical stop-state](archive/02-v4-fixed-s-mcfg/v2/RESEARCH_PAUSED_2026-11-16.md)). [Paper 12](archive/12_two-hole-distributional-learning/) gives a negative answer to the LG boundary question in a new research draft. The submission-oriented paper #2 was [`archive/02-v3-cfg-typing-classification/`](archive/02-v3-cfg-typing-classification/), **closed on 2026-12-12** in favour of Paper 11.

## Contents

The closed 02-v3/v4, 11 and 12 trees are grouped in [archive/](archive/); the active successor is Paper 13. Original paths are preserved in the pinned pre-move commit documented there.

- **[`01_fixed-h-cfg/`](01_fixed-h-cfg/)** — *Distributional Learning of Context-Free Languages under Fixed Finite-Semigroup Typing* (**TCS-D-26-00494, current R1 v231**; [submission ZIP](01_fixed-h-cfg/TCS-D-26-00494_R1_3files.zip))
- **[`archive/02-v4-fixed-s-mcfg/`](archive/02-v4-fixed-s-mcfg/)** — **#2研究MCFG** (research compendium, 2026-11-21): *Multiple Context-Free Languages under Fixed Finite-Semigroup Typing — all results of the v1 and v2 research lines*. [Compendium source](archive/02-v4-fixed-s-mcfg/main.tex) · [PDF](archive/02-v4-fixed-s-mcfg/main.pdf). Contains the frozen v2 (Plan A paper, [`v2/`](archive/02-v4-fixed-s-mcfg/v2/), EN 30 / JA 33 pp.) and v1 ([`v1/`](archive/02-v4-fixed-s-mcfg/v1/), arXiv:2605.11644).
- **[`archive/02-v3-cfg-typing-classification/`](archive/02-v3-cfg-typing-classification/)** — *Which Fixed Typings Give Polynomial Characteristic Data? A Classification for Substitutable Context-Free Languages* (**closed 2026-12-12**). Its classifications are contained in Paper 11 (`archive/11_sigma-grammar-quantitative-learning/`); the shape-of-the-bound results are parked in [`archive/11_sigma-grammar-quantitative-learning/parked/shape-of-bound-from-02-v3-2026-12-12/`](archive/11_sigma-grammar-quantitative-learning/parked/shape-of-bound-from-02-v3-2026-12-12/INTEGRATION.md) for later inclusion. Derived from the frozen `archive/02-v4-fixed-s-mcfg/v2/`; see its [OUTLINE.md](archive/02-v3-cfg-typing-classification/OUTLINE.md).
- **[`02-v5-mcfg-regular-skeletons/`](02-v5-mcfg-regular-skeletons/)** — **#2骨格MCFG** (direction A, started 2026-11-23; first draft): *Which Regular Skeletons Give Polynomial Characteristic Data for Multiple Context-Free Languages?*. Target-side boundary at every fan-out: skeletons whose syntactic semigroup is in **L ECom** (= SL∗LG). [Source](02-v5-mcfg-regular-skeletons/main.tex) · [PDF](02-v5-mcfg-regular-skeletons/main.pdf) · [research ledger](02-v5-mcfg-regular-skeletons/research/README.md)
- `03_scl-compression/` — *Finite-Monoid Compression in Syntactic Concept Lattices: Arity Hierarchies and a Pseudovariety Trichotomy* (arXiv:2608.29639)
- `04_relative-factorization/` — *Relative Prime Factorization and Finite-State Presentations under Fixed Finite-Monoid Observation*
- `05_jalc-occurrence-descriptors/` — *Finite Occurrence Descriptors for Context-Free Grammar Presentations under Monoid Typing* (JALC manuscript)
- `06_ofet/` — *Observer--Fragmentation--Exposure Tradeoffs: From rectangular CFG exposure to ordered MCFG scheduling*
- `07_Minimal_Observation_Is_Not_Enough/` — *Minimal Observation Is Not Enough: Reconstruction Tradeoffs in Identification in the Limit* (focused journal-candidate; intended third paper after #1/#2)
- `08_pacn-fixed-h-distributional-learning/` — *PAC_n and Higher-Arity VC Geometry under Fixed Finite-Monoid Distributional Typing* (exploratory research note; typed-box VC theory plus PAC-model audit for the fixed-observer CFG/MCFG program)
- **[`09_typed-fcp-fkp/`](09_typed-fcp-fkp/)** — *Frames versus Exemplars: An Exponential Gap for Syntactic Categories under Finite Observation* (research draft rev. 3, restructured for JoLLI, started 2026-11-23; 21 pp.). Syntactic categories named by finitely many contexts (frames) or kernels (exemplars) under a fixed finite observer: an exponential kernel–context gap for a global licensing condition (one mark somewhere), with lower bounds for positive-data reconstruction and for membership-query learners as applications, and a context–kernel duality under refinement of the observer, with the weak FCP as a non-monotone exception. [Source](09_typed-fcp-fkp/main.tex) · [PDF](09_typed-fcp-fkp/main.pdf) · [report (JA)](09_typed-fcp-fkp/research/REPORT_2026-11-25.md) · [ledger](09_typed-fcp-fkp/research/LEDGER.md)
- **[Paper 11: Local Groups and Commutative Fibres](archive/11_sigma-grammar-quantitative-learning/)** — one-hole word classification and ongoing formalization. The former Paper 10 and the I&C research versions are preserved in the [Paper 11 consolidation archive](archive/11_sigma-grammar-quantitative-learning/archive/consolidated-2026-12-08/README.md).
- **[Paper 12: Two-Hole Substitution and the Size of Positive Evidence](archive/12_two-hole-distributional-learning/)** — [PDF](archive/12_two-hole-distributional-learning/main.pdf) · [source](archive/12_two-hole-distributional-learning/main.tex) · [proof audit in Japanese](archive/12_two-hole-distributional-learning/AUDIT.ja.md). Polynomial evidence for every fixed finite typing at fixed fan-out bounds above one under the full tuple condition. Research draft, 2026-12-13.
- **[Paper 13: The Arity of Substitution and the Size of Positive Evidence](13_arity-and-positive-evidence/)** — TCS #2 candidate, incorporating Papers 11 and 12. [Research ledger](13_arity-and-positive-evidence/research/LEDGER.md)
- `doctoral-thesis/` — larger five-component dissertation plan for *Observation Is Not Enough — Finite Observation and Resource Tradeoffs in Identification in the Limit*; preserved as the maximal integration track
- `doctoral-thesis-minimal/` — **current minimal high-impact dissertation track** for *Identification in the Limit beyond Fixed Observation*; core = #1 + #2 + #7 MOINE; no thesis TeX yet

## Other papers

- `misc/primitive-dyck/` — *Additive Bases from Primitive Dyck Words: Regular Underapproximations, Motzkin Coding, and Digit Lifting* (IJFCS manuscript; under review; outside the doctoral-dissertation project)
