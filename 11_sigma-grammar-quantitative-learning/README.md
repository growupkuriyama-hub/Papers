# Paper 11: The Size of Positive Evidence in Typed Distributional Learning: Local Groups and Commutative Fibres

> **原稿は凍結（2026-12-13）。** 論文11の主結果（A・B・C と語作用素への移行）は論文13（[`13_arity-and-positive-evidence/`](../13_arity-and-positive-evidence/)）に包含された。投稿候補は論文13とし、この原稿は単独では投稿しない。Lean の形式化は論文13の一穴部分の裏付けとして継続してよい。

Takayuki Kuriyama. TCS manuscript for author review; not submitted.

- **English:** [PDF](main.pdf), [TeX](main.tex). Run `latexmk -pdf main.tex` here, keeping `word-learning-en.tex` and the `typing-*-en.tex` inputs beside it.
- **日本語:** [PDF](japanese/main_JP.pdf)、[TeX](japanese/main_JP.tex)、[ビルド方法](japanese/README.md)。英日で定理・表示数式・参照・文献を同期済み。
- **A.** Failure of commutativity at a transient idempotent forces exponential evidence with the original fixed alphabet.
- **B.** For every finite semigroup, commutativity of the positive fibres at all transient idempotents exactly characterizes polynomial expanded evidence under the fixed word typing.
- **C.** The criterion is decidable before learning (polynomial time from a multiplication table; O(|Q|²|Σ|) from automaton letter transitions). At the semigroup level, every onto typing into S has polynomial evidence iff S ∈ LG (Corollary 6.1).

The main upper bounds use the paper's word reconstruction and learner; only the companion-operator corollary uses results of arXiv:1409.6247v5. The lower bounds concern arbitrary operators with characteristic samples and TxtEx learners of the whole fixed class. Expanded total cost, cardinality and running time are separate.

- [Local period proof and verification](research/local-period-2026-12-13/STATUS.md) · [previous bilingual edition](archive/pre-local-period-2026-12-13/). The new proof gives a common degree of 30 for the two evidence costs. The existing Lean development remains pinned to its earlier proof. The new lemmas and degree have not been formalized here.
- [Significance revision: Result C, semigroup-level corollary, why earlier bounds were polynomial](research/significance-2026-12-11/STATUS.md); [its predecessor](archive/pre-significance-2026-12-11/).
- [R1 response](research/referee-r1-2026-12-11/RESPONSE.md), [R2 response](research/referee-r2-2026-12-11/RESPONSE.md), and [notation audit follow-up](research/notation-collisions-2026-12-11/STATUS.md). Theorems 4.2 and 5.2 prove A and B, respectively; Section 6 proves C.

- [Result C and the former shortening theorem: full bilingual source and PDF archive](archive/pre-word-only-2026-12-11/). [Word-only revision and checks](research/word-only-2026-12-11/STATUS.md).

- [Redundancy revision: removed, merged and simplified passages](research/redundancy-2026-12-11/STATUS.md); [its predecessor](archive/pre-redundancy-2026-12-11/).
- [Parked from the closed 02-v3: shape of the bound (linear-factor lower bound, quadratic local-group bound, binary U₁ typing), ready for later inclusion](parked/shape-of-bound-from-02-v3-2026-12-12/INTEGRATION.md); not yet in the paper.
- [Lemma 4.1 and Theorem 4.2 shortened in the main text, with full proofs in Appendix B (2026-12-12)](research/lower-appendix-2026-12-12/STATUS.md); [its predecessor](archive/pre-lower-appendix-2026-12-12/).
- [Predecessor of the abstract revised from the viewpoint of the TCS #1 referees (2026-12-12)](archive/pre-abstract-tcs1-lens-2026-12-12/).
- [Predecessor of the plain-first abstract and introduction](archive/pre-plain-first-2026-12-11/); [predecessor of Corollary 7.5](archive/pre-tcs1-operator-2026-12-11/); [predecessor of the shortened Branching trees paragraph](archive/pre-branching-trees-2026-12-10/); [predecessor of the notation change h → s](archive/pre-notation-s-2026-12-10/); [predecessor of the expanded Examples 2.1–2.2](archive/pre-sec2-examples-2026-12-10/); [predecessor of the compressed §1.6](archive/pre-intro-1-6-compress-2026-12-10/); [predecessor of §§1.4–1.5 tightening](archive/pre-intro-1-4-1-5-tighten-2026-12-10/); [predecessor of §§1.1–1.3 tightening](archive/pre-intro-tighten-2026-12-10/); [predecessor of the rewritten Introduction](archive/pre-intro-rewrite-2026-12-09/) (EN 28 / JA 27 pages).
- [General-minimum proof and verification](research/general-minimum-2026-12-09/INTEGRATION.md), [previous 28/26-page edition](archive/pre-general-minimum-2026-12-09/).
- [Verification and finite checks](research/typing-classification-2026-12-08/VERIFICATION.md), [revision report](research/typing-classification-2026-12-08/REPORT.md), [progress](PROGRESS.md).
- [Section 7 follow-up: reference audit and transducer-product thickness](research/section7-followup-2026-12-08/REPORT.md).
- [Exact previous English/Japanese originals and PDFs](archive/pre-typing-classification-2026-12-08/), [parked proofs](parked/typing-classification-2026-12-08/), [omission index](archive/OMITTED_INDEX.md).
- [Consolidation archive](archive/consolidated-2026-12-08/README.md): former Paper 10 and I&C research. [Author checklist and submission drafts](submission/tcs/).
