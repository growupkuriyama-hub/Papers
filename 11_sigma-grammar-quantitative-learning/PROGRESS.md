# PROGRESS

## Current TCS manuscript · 2026-12-11 (what the paper does, stated in §1.2)

- §1.2 now ends with a paragraph answering what the paper does: no new learning algorithm (qualitative theory known from Yoshinaka 2015, which covers MCFG and tree grammars, and TCS #1); the learner is Yoshinaka's restricted to same-type merges, and the lower bounds hold against every learner of the class; the question is how much positive data is needed; the main results concern CFGs, proved by reading words as unary trees in Yoshinaka's framework (no special treatment of the empty word or normal forms), and the same framework carries the question to branching trees (C); MCFG left open.
- §1.4 opens by pointing back to §1.2 (new label `sec:typing-the-comparisons`). The conclusion adds that whether an analogue of (F) decides MCFG evidence is unknown.
- Local builds: English 34, Japanese 32 pages, no warnings. No theorem or display changed. Japanese synchronized; `check_alignment.py` re-pinned and PASS. Not submitted.

## Historical TCS manuscript · 2026-12-11 (plain-first abstract and introduction)

- Abstract reordered: question, then the \(s_1\)/\(s_2\) contrast, then the criterion in plain words ("for every type that repeats to itself and around which some change cannot be undone, all words of that type are powers of a single word"), then the semigroup statement. Result C in one sentence; the proof-technique sentence removed.
- Semigroup notions stated first in plain words, then named, as in TCS #1: typing (§1.2), kernel, syntactic morphism, \(U_1\) as the two-element semilattice that loses information for good (§1.3), fresh identity (§1.4), idempotent / bad idempotent / local monoid / local group / positive fibre and (F) as "powers of a single word" (§1.5), minimal ideal, Rees matrix form, rectangular group, group framed by the sentinel, Simon's factorization forests (§1.5 proof ideas), transformation semigroups (§1.6).
- "Reading the theorem" opens with a rule of thumb and a four-row table (parity, first/last letter, \(s_1\), \(s_2\)).
- Local builds: English 34, Japanese 32 pages (+1 each), no warnings. No theorem, label, citation or display changed. Japanese synchronized; `check_alignment.py` re-pinned and PASS. [Predecessor commit](archive/pre-plain-first-2026-12-11/). Not submitted.

## Historical TCS manuscript · 2026-12-11 (TCS #1 dependency confined to Corollary 7.5)

- Main Theorem B no longer mentions Corollary 7.5; the statements of the main theorems do not refer to TCS #1.
- §1.5 "Relation to the companion paper": the doubling family and the one-word comparison come from TCS #1 and are restated and proved here; Corollary 7.5 is the only result that uses results of TCS #1, and the main theorems do not depend on that paper.
- §7.3: a sentence before Corollary 7.5 says it is the only place using TCS #1 results, used as stated, with arXiv v5 numbering.
- Checked: every other citation of TCS #1 is attribution or notation (§1.2, §1.3, §1.4, Lemma 3.8, §5, §6). Local builds: English 33, Japanese 31 pages, no warnings. Japanese synchronized; `check_alignment.py` re-pinned and PASS. Not submitted.

## Historical TCS manuscript · 2026-12-11 (Corollary 7.5: the TCS #1 word operator)

- New Corollary 7.5: (F) holds iff the word reconstruction operator \(\mathsf{Rec}_s\) of TCS #1 has characteristic samples of total length polynomial in \(|G|,\tau_G\). Lower side: Theorem 6.2 applies since \(\mathsf{Rec}_s\) has characteristic samples throughout the class (TCS #1 Thm 5.3). Upper side: the equivalent word grammar built in the proof of Theorem 7.1 (before the unary conversion), put in TCS #1's BUNF, has polynomial typed thickness; TCS #1 Lemma 6.2 and Theorem 5.3 finish. No identification of the word and tree operators. Locking: the repeat-update learner of Prop. 3.7 on \(\mathsf{Rec}_s\); no claim for TCS #1's conservative learner.
- Main Theorem B and the "Relation to the companion paper" paragraph mention the corollary; §7.2 labelled `sec:fibre-slices`. No forward reference outside the introduction.
- Checks recorded in [research/tcs1-learner-2026-12-11/NOTE.md](research/tcs1-learner-2026-12-11/NOTE.md) (TCS #1 numbering verified against the R1/arXiv v5 PDF). Correctness is that of Theorem 7.1; the independent audit of §7 remains open.
- Local builds: English 33, Japanese 31 pages, no warnings. Japanese synchronized; `check_alignment.py` re-pinned and PASS. [Predecessor commit](archive/pre-tcs1-operator-2026-12-11/). Not submitted.

## Historical TCS manuscript · 2026-12-10 ("Branching trees" stated by definition)

- §1.4 "Branching trees" replaced by a definition: result C concerns trees over an arbitrary ranked alphabet (symbols with two or more children), where a node's value can depend on several subtrees and a one-hole context can carry fixed side subtrees; placed in Yoshinaka's framework with holes as sorts. Removed the adverb-adjunction example (its fixed sibling made the context act like a single letter and its derivations were a chain, so it did not illustrate what is new in C), the Swiss German sentence and the TAG sentence; Shieber 1985 and Kepser–Rogers 2011 removed from the bibliography.
- §1.4 now notes that "monadic" refers to the number of holes, not to the number of children of a symbol. §1.5: the alias example *usually/often* removed ("as \(b\) joined \(a\)" remains).
- Local builds: English 32, Japanese 31 pages. No theorem, label or reference changed. Japanese synchronized; `check_alignment.py` re-pinned and PASS (26 bibliography entries). [Exact predecessor](archive/pre-branching-trees-2026-12-10/). Not submitted.

## Historical TCS manuscript · 2026-12-10 (typings written \(s\) throughout)

- Every typing is now \(s\), as in TCS #1: signature typings and tree observers (\(s\), \(s'\), canonical lift \(\hat s\)), \(s\)-substitutable, \(\mathcal C_s\), \(\tau^{\mathrm{typ}}_s\), \(\tau^{\mathrm{rep}}_s\), \(G^s,n_s,R^s\), \(\mu(G,s)\), \(\mathsf{Rec}_s\). In Example 2.1 the extended typing is still written \(s_1\).
- To avoid clashes: the unary observer of a word typing \(s\) (was \(h_s\)) is \(s_\bot\), with lift \(\widehat{s_\bot}\); Theorem 7.1 and §5 name the tree operator \(\mathsf{Rec}_{\widehat{s_\bot}}\), distinct from the word operator \(\mathsf{Rec}_s\) of TCS #1; Main Theorem B says "applies the tree reconstruction and its text learner to the unary realization". Other letters formerly written \(h\): the exponent in \(X^\ell Y\) (§1.5, §6, Appendix A), the subgroup order \(\theta\) (§7), the Rees group element \(g'\) (§7.3). The tree label \(\mathit{s}\) in the adverb example is now \(\mathit{sent}\).
- Notation only; no statement or proof changed. English 33 / Japanese 31 pages locally. Japanese synchronized; `check_alignment.py` re-pinned (main and split sources) and PASS. [Predecessor commit](archive/pre-notation-s-2026-12-10/). Not submitted.

## Historical TCS manuscript · 2026-12-10 (Examples 2.1–2.2 written out)

- Example 2.1 (the opening example as a two-sorted signature) now spells out the objects of each sort (including the bare leaf and the hole), the four operation symbols with their profiles, why the node count is additive with costs 1/1/0/1, the typing on both sorts (identity, the map \(\alpha\) of \(a\), the constant map; comp as composition, plug as evaluation at \(\mathbf 1_\sharp\)) and the copy of \(U_1\).
- **Correction:** in this tree version the ordinary thickness is 2 (\(S\) yields \(c(\bot)\)) and the typed thickness is \(2^n+1\) (\(S\) with type 1 yields \(a^{2^n}(\bot)\)); the previous text said one and \(2^n\), which are the values of the word grammar of §1.3. Checked by brute force for \(n\le5\). Example 2.2 now records the word values and the one-node difference.
- Example 2.2 (words and ground trees) now explains the operations and costs, that the word signature has infinitely many symbols, the normal form of CFG rules (with \(Z_a\to a\) for mixed rules), why \(s\) is a homomorphism, why the tree grammars are RTGs, and that a finite tree observer is a bottom-up DTA without accepting states, with \(\Gamma=\{\bot,a,c\}\) linking back to Example 2.1 and §1.4.
- Local builds: English 33 pages, Japanese 31 pages (+1 each). No theorem, label, citation or display changed. Japanese synchronized; `check_alignment.py` re-pinned and PASS. [Exact predecessor](archive/pre-sec2-examples-2026-12-10/). Not submitted.

## Historical TCS manuscript · 2026-12-10 (Introduction §1.6 compressed)

- §1.6 "Related work and scope" compressed by about 30% (321 → 225 words). Removed sentences that repeat §§1.1–1.5 (Yoshinaka 2008 as motivation for fixing a typing; inheritance from Yoshinaka 2015; pair-graph vs fibre test; Rees structure and Simon forests, no new qualitative learner) or later sections (Fernau's literal leaf labels, stated with an example after Definition 3.1; Yoshinaka 2015 section pointers in Section 3).
- Kept: Kasprzik–Yoshinaka cardinality bound, CKKY 2016, typed lambda substructures, PMCFG, preclones, Knuutila–Steinby, transformation semigroups (now pointing to the test in Section 7.6), and the measure paragraph (total size vs cardinality and running time, O(n) cardinality in A, Kasprzik's node counting, not probabilistic sample complexity).
- Every bibliography entry is still cited. Local builds: English 32 pages, Japanese 30 pages (both unchanged). No theorem, label or display changed. Japanese synchronized; `check_alignment.py` re-pinned and PASS. [Exact predecessor](archive/pre-intro-1-6-compress-2026-12-10/). Not submitted.

## Historical TCS manuscript · 2026-12-10 (Introduction §§1.4–1.5 tightened)

- §1.4 compressed: the standard tree-grammar background (unary trees, bottom-up observers, simple/monadic CFTGs, TAG) is stated briefly for specialist referees; the paper's own framing (fresh identity \(\mathbf 1_\sharp\), canonical lift, positive translation semigroup, recovery of \(U_1\), unary realization, adverb example for C) is kept. Four paragraphs merged into two.
- §1.5: local groups (LG) are now defined before the Main Theorem, which uses them in C (previously defined only afterwards); set-driven operator glossed; "Reading the theorem" no longer repeats the \(s_1\)/\(s_2\) contrast of §1.3; "Why fibres matter" renamed "Proof ideas" and tightened; relation to the companion paper shortened. Main Theorem text unchanged.
- About 18% fewer words in §§1.4–1.5 (1665 → 1370). Local builds: English 32 pages (unchanged), Japanese 31 → 30.
- No theorem, label, citation key or display changed; references to §1.3 from §1.4 dropped (both editions). Japanese synchronized; `check_alignment.py` re-pinned and PASS. [Exact predecessor](archive/pre-intro-1-4-1-5-tighten-2026-12-10/). Not submitted.

## Historical TCS manuscript · 2026-12-10 (Introduction §§1.1–1.3 tightened)

- §§1.1–1.3 rewritten for concision with the TCS #1 referees in mind (R1: terms glossed at first use, no repeated points; R2: why a fixed typing matters and what is new relative to Yoshinaka). About 12% fewer words (1209 → 1058); English one page shorter in a local build, Japanese unchanged in length.
- Kept: Gold/Angluin, Harris, Clark–Eyraud, Yoshinaka, the *dog/dogs* agreement example, the negation typing \(s_1\), the doubling grammar, \(s_2\) and \(W_n\), the central question. Removed: the MCFG operation example, the repeated "why a typing helps" sentence, and the closing remark on window-and-group bounds (it is in "Reading the theorem").
- Added: one-line glosses of semantic locking sequence; \(s\) is fixed for the whole class, not chosen per target; \(W_n\) and \(W_n^-\) stated as \(\sim_{s_2}\)-substitutable (rechecked by brute force for \(n\le3\)).
- No theorem, label, reference, citation key or display changed; Japanese synchronized; `check_alignment.py` re-pinned and PASS. [Exact predecessor](archive/pre-intro-tighten-2026-12-10/). Not submitted.

## Historical TCS manuscript · 2026-12-09 (Introduction rewritten)

- **English 31 pages; Japanese 29 pages.** Section 1 rewritten from the motivation down: Gold/Angluin and Harris's distributional idea; substitutability and its failure on agreement (*dog/dogs*); typings as finite prior knowledge of morphosyntactic features; the price of a typing (negation typing into U_1, typed vs ordinary thickness, the one-word-difference lower bound of the companion paper); words, trees and observers (simple CFTGs, monadic case and TAG, an adverb-adjunction example, the canonical lift, the unary realization); Main Theorem unchanged; how to read it (local groups, letter assignment, aliases as synonyms); proof ideas; related work and scope; organization. New references: Gold 1967, Angluin 1980, Harris 1954, Shieber 1985, Kepser–Rogers 2011. No statement, proof or later section changed.
- Narrative order (both editions): no forward references after the Introduction. §2 retitled 'Typed thickness and shortening' with a purpose paragraph, Example (words and ground trees; finite tree observers) and Example (cancellation number for U_1 vs parity); §3 no longer uses tree notions from §4; the minimal-ideal finish moved from Appendix A into §7 (\texttt{sec:minimum}); signature symbol \(\mathcal F\) (was \(\Sigma\)); JA terms unified (観測器, 標準的持ち上げ).
- Symbol clashes removed (both editions): generated objects \(u,u'\) (§3); semigroup elements \(t\) in \(e\mathsf Se\); words/maps \(\varphi,\psi\) in the non-LG thickness bound; unary realization map \(\iota\); length bounds \(\Theta_1,\Theta_2\) (not \(U_1\)); Rees indices \(\xi,\eta\) and gaps \(E_i\) (not \(\lambda,\mu,U_i\)); name \(\Xi\) of \(z\) (not \(T\)); literal \(y\) (not \(r\)); groups \(\mathbb G\) and cancellation length \(\Upsilon\) in §4 (not \(G,H\)).
- Notation aligned with TCS#1 (both editions): semigroups \(\mathsf S\), distributions \(\mathcal D_L\), empty word \(\lambda\), word contexts \((u,v)\) around a factor \(x\), fresh identity \(\mathbf 1_\sharp\), \(\sim_s\)-substitutable, \(U_1=\{1,\zeta\}\), ordinary thickness \(\tau_G\), typed thickness \(\tau^{\mathrm{typ}}_h(G)\), operator \(\mathsf{Rec}_h\); start symbols \(S\).
- Abstract rewritten (both editions): setting, question, the fibre criterion as one iff, the marker example, the tree boundary, one sentence on technique.
- [Exact predecessor](archive/pre-intro-rewrite-2026-12-09/). Author approval pending; not submitted.

## Historical TCS manuscript · 2026-12-09 (all finite word typings)

- **English 28 pages; Japanese 26 pages.** B no longer assumes that the minimal ideal is a rectangular group: (F) is necessary and sufficient for each fixed finite-semigroup word typing and its unary realization. A and C are unchanged; general fixed branching remains open.
- [Integration and verification](research/general-minimum-2026-12-09/INTEGRATION.md), [full research proof](research/general-minimum-2026-12-09/PROOF.md), [exact predecessor](archive/pre-general-minimum-2026-12-09/). Author approval and submission remain separate.

## Historical TCS manuscript · 2026-12-08 (fixed-typing classification)

- **English 28 pages; Japanese 26 pages**, including the new appendices. A proves the fixed-alphabet necessary condition; B proves exact classification for rectangular-group minimal ideals; C gives the extension-stable tree boundary. General fixed branching and general nonrectangular minima are not classified.
- [Verification](research/typing-classification-2026-12-08/VERIFICATION.md), [Japanese report](research/typing-classification-2026-12-08/REPORT.md), [exact predecessor](archive/pre-typing-classification-2026-12-08/) and [parked material](parked/typing-classification-2026-12-08/). Section 2 and the declaration texts are unchanged. No change to the formalization or to other papers. Author approval pending; not submitted.

- §7 の再査読対応：出典と証明概略を追加し、文法積の通常の厚さを状態対ごとに証明した。英日とも頁数の増減なし。[報告・有限回帰](research/section7-followup-2026-12-08/REPORT.md)。

## Historical TCS candidate · 2026-12-08 (review fixes)

- **English 33 pages; Japanese 33 pages**, including Appendices A and B. New Definition 4.1 (presentation size, (k,b)-polynomial evidence) and Proposition 6.3 (polynomial evidence under context sharing); a paragraph relating the results to the string case and Paper 01; Data availability and competing-interest sections. See the [review-fix report](research/review-fixes-2026-12-08/REPORT.md) and the [exact 31/31-page predecessor](archive/pre-review-fixes-2026-12-08/). Author approval is pending; not submitted.

## Historical post-compression audit · 2026-12-08

- **English 31 pages; Japanese 31 pages**, including Appendices A and B. Proposition 6.2 now states the bounds on the presenting grammar; Lemma 7.4(ii) specifies which siblings are inspected. The introduction and conclusion distinguish evidence size from sample cardinality and learning time. See the [audit report](research/post-compression-audit-2026-12-08/REPORT.md). Author approval is pending; not submitted.

## Historical compression checkpoint · 2026-12-08

- **English 30 pages; Japanese 31 pages**, Appendices A and B included. Prose rewritten throughout; all statements, hypotheses and proof steps kept. Former Corollary 8.3 merged into Corollary 6.3. [Compression report](research/compress-2026-12-08/REPORT.md); [exact 35/33-page predecessor](archive/pre-compress-2026-12-08/).

## Historical rank-zero sharing checkpoint · 2026-12-08

- **English 35 pages; Japanese 33 pages**, Appendices A and B included.
- New Proposition 6.2: at parameter bound zero, characteristic samples and locks have polynomial subtree-DAG size for every observer. Corollary 6.3: after the alias extension, every non-LG observer separates regular and monadic classes in the DAG measure. The tag-spacing lemma is folded into Lemma 7.4(ii); negated projection is Thm. 7.5 and the minimal branching classification is Thm. 7.6.
- [Report and finite regression](research/rank-zero-dag-2026-12-08/REPORT.md); [exact 34/32-page predecessor](archive/pre-dag-2026-12-08/). Author review and AI declaration approval are pending; no submission.

## Historical sharpening checkpoint · 2026-12-08

- **English 34 pages; Japanese 32 pages**, Appendices A and B included.
- New cancellation-free evidence ceiling (Prop. 3.8), abelian affine RTG upper bound (Cor. 6.1), and sharper local-group constants. Negated projection is Thm. 7.6; the minimal branching classification is Thm. 7.7; the extension lower bound is Thm. 5.3.
- Spine transfer, parser subdivisions and recurring cut checks share proved lemmas. Expanded and DAG sizes remain distinct.
- [Report and finite regressions](research/sharpen-2026-12-08/REPORT.md) and [exact 32/31-page predecessor](archive/pre-sharpen-2026-12-08/).
- [Further proved refinements and research limitations](research/sharpen-2026-12-08/second_pass.md) are separate from the manuscripts. Author review and AI declaration approval are pending; no submission.

## Historical tightening checkpoint · 2026-12-08

- **English 32 pages; Japanese 31 pages**, both including Appendices A and B.
  Both were rebuilt with latexmk without warnings, undefined references or
  overfull boxes. Structural checks match all 44 labels and 24 displayed
  equations. No mathematical statement or AI declaration was changed.
- §7 gives negated projection as the full-cut example of the affine
  boundary; Appendix B points back to it for binary negated projection
  and retains the other arities/cases. Corollary 8.3 pairs that monadic
  lower bound with the affine RTG upper bound.
- [Native affine regression sources and logs](research/native-affine-checks/);
  [full change report](research/tighten-2026-12-08/REPORT.md).
- [Exact pre-edit archive (EN 33, JA 32)](archive/pre-tighten-2026-12-08/).
  Author verification and AI declaration approval are still pending.
  Neither submission nor external contact was made.

## Historical checkpoints below

The remaining dated entries are historical, not current submission
instructions or current mathematical status.

## Historical TCS candidate · 2026-12-07

- Submitted nowhere. TCS candidate is maintained on `11/tcs-final-2026-12-07`.
- Removed the syntax-labelled pair criterion and its general rank-zero polynomial bound from the bilingual manuscript. The map-labelled LG criterion, semigroup-preserving extension boundary, exact minimal branching result, rank-zero comparison, and expanded-input update bound remain.
- Archived exact pre-split English/Japanese TeX and PDFs in [archive](archive/pre-tcs-split-2026-12-07-6ecd224/), with cryptographic hashes and restoration instructions.
- English 29 pages, Japanese 27 pages. Clean TeX builds and alignment: 45 labels, 19 bibliography entries, 68 references and 20 mathematical displays. Finite regressions rechecked: two/three-state pair graph, two-hole obstruction, type-filter examples, size formulae and four local coding gadgets.
- [Author checklist and draft submission materials](submission/tcs/). Author approval and journal submission remain separate.


Last verified remote SHA before the commit adding this line: cd819daa02dd (branch 11/claude-sigma-quantitative-2026-12-06).
Base: main 7b0a05c0ae2e194cf2a255ec232ef69a8a55ea7d; paper 10 main.tex blob 003f45ea2eebc29983867defca2a2675f7d8f18f.

## Historical state (22-page draft, 2026-12-07 JST)
- main.tex (English, master) compiles with pdfLaTeX/latexmk, 22 pages, no overfull boxes, no undefined refs.
  main.pdf is in sync with main.tex at the commit that contains this file (sha256 prefix of main.pdf: ce110b74613f3d61; of main.tex: c0df99b99e252fc4).
- Proven (CHECKED-LOCAL only; no independent audit): see research/LEDGER.md (T1-T7, P1-P10, L1-L3, C1-C2, E1-E2).
- New results (relative to papers 10, 02-v3, 02-v4, Yoshinaka 2015):
  1. thm:cftg-poly / thm:dichotomy: lift of a tree typing to simple CFTGs; polynomial iff all basic translations bijective
     (for observers with at least one bijective translation). Non-lifting example: affine Z2 with constant op.
  2. prop:lg-kappa / cor:lg-iff: S in LG iff finite cancellation number on positive types (strings, tuples, trees);
     gives reps linear in mu*theta (CFG, MCFG) -- same shape as 02-v3 / 02-v4 bounds, new uniform proof (f>=2 nonabelian
     still uses the 02-v4 block lemma).
  3. prop:empty: empty components make the trivial fresh-identity typing exponential at fan-out 2.
  4. thm:charsample with tau_rep; ex:detour (tau exponential, tau_rep constant).
  5. cor:nonlifting(iii): semigroup observers with a bijective translation lift polynomially iff group;
     right-zero (rightmost-leaf) observer: polynomial for RTG/CFG, exponential for monadic simple CFTG (TAG-like).
  6. Appendix A re-proves the lemmas borrowed from paper 10 (word form, conjugation identity, LG facts).
- Refuted / corrected during the session: contexts must be function representations (term-contexts make CON(d) infinite);
  the first version of prop:lg-kappa ignored several close components of one variable (merging templates) -> clusters.
- Open: q:cftg (observers without bijective translation); learning-level lower bound for CFTG non-lifting;
  structural condition for transferring conjunctive lower bounds (Section 7.2).

## Next concrete operations
1. Independent audit (another model/human) of thm:cftg-poly (pattern lemma, Mirsky split, power-algebra cancellation),
   prop:lg-kappa (cluster counting, Rees formulas), thm:charsample.
2. Q1: restricted kappa with bases = non-identity types; try LG-window argument on chains in M_h^+.
3. CFTG learning lower bound: unary alphabets, fresh-identity typing of the identity context, compare with 02-v3 U_1
   two-letter targets; check suffix (sort-0) substitutability. Notes in research/attempts/D_cftg_lower_bound.md.
4. Japanese translation after mathematical core is fixed.



## Round 2 verified manuscript checkpoint
- Last verified predecessor: `dbf6be5d5e44a879270283d266bd184e195d27af`. English final-for-this-round PDF: 30 pages, 66 labels, no compiler warnings, unresolved references or overfull boxes. TeX blob `65f74c11e63345ef21f940c38bc816e877d5f11e`; PDF blob `355f2edcc4f05ec7ea47c1ac4b53c52f43635810`. Earlier checkpoints are preserved on this branch.
- Main results: same-observer positive-data separation (also for ordinary subtree DAGs), polynomial-size signature-native straight-line characteristic descriptions, complete typed-thickness dichotomy on unary alphabets and on arbitrary ranked alphabets on ≤5 states, and an effective restricted-cancellation test. Finite checks are separate from proofs.
- The MCFG noncommutative dependency now has a self-contained Ramsey proof in the appendix, with credit to 02-v4 for the existing block lemma and sharper bound.
- Next concrete operations: (1) settle the general six-state rank-four half-overlap case; B7 gives an explicit methodological obstruction but also a positive layered proof for that example; (2) compare against the full Kasprzik–Yoshinaka 2011 through authorized access and deepen the novelty review; (3) trim the survey material around the focused tree and evidence theorems before author review. No posting, PR, merge or new recurring task.

## Round 3 manuscript checkpoint
- Verified predecessor `99f7594873588321040c152f0fffbd77c440e231`. English PDF: 26 pages, 59 labels, clean LaTeX build. TeX blob `a1ec2548cd1dfe5061efe4e596064d1b398205c8`; PDF blob `ff5d955f387850cbcc074172d6d36ec103ef735b`.
- All finite observers: at fixed positive parameter rank and rule rank allowing binary composition, typed thickness is polynomial exactly on the local-group side. Branching-path proof closes the former six-state question. Pair-graph recognition is polynomial on explicit operation tables.
- Actual data: two-state comb observer is minimal; proof now explicitly treats the identity context. Same transformation semigroup admits polynomial actual data on a different unary signature via 02-v3's prior isolated-letter theorem. Explicit reconstruction and explicit RTG outputs can be superpolynomial on compressed characteristic input, but compact hypotheses remain open.
- Round 2 source and PDF remain in Git. New proof notes and reproducible experiments are under research/round3. Next: compact-hypothesis learning, actual-evidence characterization, full-text Kasprzik--Yoshinaka original comparison, and author verification. No external submission.

## Minimal self-contained revision (historical, 2026-12-07 JST)
- Previous branch checkpoint `059fb0db8744db93477a46f04072d171f32f7d3a`. Latest canonical PDF: 13 pages; 26-page baseline independently rebuilt from the preserved copy. TeX blob `e675e0a071227f0a039b94ba7a135177a699d82e`; PDF blob `454c2e5e5241e45f8f54e16e881a2423fb2c9208`.
- Main mathematical inventory and the open submission gates are in `research/minimal/`. Companion preprints are credited but not needed in any proof. All omitted material remains in `archive/` and earlier research records remain in place.
- Next: obtain an authorized full copy of Kasprzik–Yoshinaka (2011) if available, check the final manuscript and AI declaration with the author, then reassess submission. No submission made.

## Referee-response revision (2026-12-07 JST)
- Archived the 13-page copy (main `23608523e4d4812fc02d2c79daf0ff55780ec86a`). TeX/PDF at that checkpoint: 15 pages, clean compile and visual check. TeX blob `7da69c19bbe1e0b69a2c089129086a6bd89f6f46`; PDF blob `f77c70d5e4f45609418813e9d4020ed6ae3a0187`.
- [Point-by-point response](reviews/RESPONSE_TO_CLAUDE_2026-12-07.md). LG classified quantity and rank bounds made explicit; learning statement and compression assumption repaired. KY2011 full-text comparison, author approval and final AI disclosure remain open. No submission or arXiv action.

## Non-LG actual-evidence check (2026-12-07 JST)
- The proposed fixed-signature universal lower bound is false: two observers on the same three-unary/one-nullary alphabet have the same non-LG translation semigroup and opposite evidence behavior, by the pinned Paper 02-v3 representative bound and a repeated-delimiter construction.
- Every non-LG observer nevertheless admits a same-carrier, same-semigroup extension (three unary aliases and one nullary) with exponential expanded/DAG evidence at ranks (1,2). Full proof and finite tests: [research/non-lg-evidence/RESULT.md](research/non-lg-evidence/RESULT.md). Manuscript/PDF unchanged; the counterexample uses an unpublished companion result explicitly.

## Terminal-extension results integrated into manuscript (2026-12-07 JST)
- Canonical manuscript is now 17 pages. New Section 6: Theorem 6.1 proves the universal exponential lower bound after adding three unary terminals and one nullary without changing the positive translation semigroup; Corollary 6.2 characterizes polynomial evidence stable under such extensions.
- The fixed-signature comparison explicitly uses the pinned unpublished Paper 02-v3 isolated-letter bound on the upper side; neither of the new numbered results imports that theorem. The word-factor proof covers both the repeated and distinct delimiter cases. The previous 15-page source and PDF were archived before editing.
- TeX blob `a8f9ffa1127351df12b379540cac40451eb3ed8c`; PDF blob `111f2f7d3dc69151a5f5225b9a9c0ecb3bed8465`. Clean local latexmk build, visual check of added section, and the existing parser/idempotent regression script rerun through parser level 4 and carrier size 3. No submission made.

## Fixed-branching checkpoint (2026-12-07 JST)
- New native lower bound without adding symbols (one binary negated projection and one leaf), alongside the 2-state affine RTG dichotomy and relative conjunction from Paper 10. 22-page PDF checked; old 17-page baseline archived. [Scope and tests](research/fixed-branching/MANUSCRIPT_CHECKPOINT.md). The full fixed-signature branching conjecture remains open.

## Complete minimal branching boundary (2026-12-07 JST)
- Theorem 8.2 and Corollary 8.3 complete the one-binary/one-leaf, two-state dichotomy and give literal subalphabet transfer. Other branching signatures remain open. 25-page PDF built and checked; old 22-page version archived.
- TeX blob `c0c8bfe6dce11f9f4d8ede8ff664e1112ae0a2f3`; PDF blob `22de062273115cbe29e148dfaecc56d2cede0aae`. [Audit and checks](research/fixed-branching/MINIMAL_DICHOTOMY.md). No submission.

### Evidence proof refactor and parameter scope (2026-12-07)

- The title, abstract and introduction now prioritize the extension-stable
  LG boundary, the native monadic boundary on the minimal branching signature,
  and the same-semigroup unary counterexample.
- Section 8 separates parser subdivision from a binary-spine coding lemma.
  Figure 1 shows phases and spine, tag, and anchor cuts. The three code checks
  retain their distinct height tests, anchor exceptions, and orientation cases.
- The native theorem is explicitly for parameter bound one. The manuscript
  gives a verified two-hole obstruction for the existing negated-projection
  language. This refutes a direct lift of the witness, not the general
  fixed-signature conjecture for higher parameter bounds. The LG upper bound
  still holds there. Extension witnesses use unary outputs and have no
  accepted applications of higher-rank operands.
- The previous TeX/PDF are preserved in
  `archive/pre-evidence-refactor-2026-12-07-c0dbfaa/`.
- Next research step: a higher-rank native construction would need to prevent
  a tag hole from moving relative to fixed spine phases, or prove such moves
  have identical distributions on all admitted plug tuples.

### Submission-facing introduction (2026-12-07)

- An opening contributions list and a three-part Main Theorem
  collect the existing extension-stable, fixed minimal branching,
  and fixed unary evidence results. The proofs and the monadic
  scope of the native lower bound are unchanged.
- The introduction separates what is inherited from Yoshinaka
  (qualitative framework, reconstruction and sample cardinality)
  from what is measured here (total positive evidence size).
  It explicitly disclaims higher-rank fixed-signature conclusions
  and efficient learning from compressed input.
- The AI-declaration heading, location and structure match Paper 01
  and its archived TCS revision. This draft records the actual
  assistance and leaves author review and approval explicitly
  pending; it does not certify that they already happened.

### Primary-source comparison (2026-12-07)

- Inspected the eight source texts supplied in Reference Reader 13 and
  checked the relevant sections of Yoshinaka (2015).
- Revised the credit to Kasprzik–Yoshinaka and the comparisons to Fernau,
  Clark et al., Yoshinaka–Kanazawa, the reversibility sources, and Lohrey
  et al. The signature-native compression argument now explicitly credits
  the known linear straight-line versus subtree-DAG size gap.
- No change to the three main claims, proofs, or rank scope. The
  [source audit](research/REFERENCE_READER_13_AUDIT.md) records exact
  locators and successful finite rechecks.

### TCS #1-lens mock referee revision (2026-12-07)

- Main Theorem is now self-contained in two parts; the unpublished
  isolated-letter comparison is explicitly conditional in Section 6.1.
- New output-fibre lemma and a proof of untyped failure after filtering
  for every n >= 2 in the two word encodings. The lower bound under
  aliases preserves the polynomial clone as well as the semigroup.
- Tree-cut hypotheses now use node addresses and application/plug sets.
  Added a level-independent gadget check and notes on its limits.
- Added explicit fixed-rank classes, infinite XNOR example, scope and
  representation table, anchored references and current reproducibility.
- See [point-by-point response](reviews/RESPONSE_TO_TCS1_LENS_2026-12-07.md).
  Manuscript remains an author-review draft. Further compression and
  independent human review remain open.


## 2026-12-08 — TCS consolidation

- Paper 10 and I&C are archived under `archive/consolidated-2026-12-08/`;
  the original Paper 10 tree (469 files) is unchanged there.
- The TCS candidate centers the extension-stable LG boundary, precise
  monadic fixed-signature results and the negated-projection separation.
  The original consolidation used a separate supplement; it has since been superseded by Appendices A and B in the main PDF.
- The companion proofs retain the fixed observer, parameter and operand
  scopes. Expanded-tree, subtree-DAG and context-sharing costs are not
  conflated. No theorem about all high-arity nonaffine signatures is added.
- Next author gates: review both full fixed-signature proofs, obtain
  human mathematical feedback if possible, and approve the AI
  declarations and related-work disclosures before any submission.


## 2026-12-08 — proofs included in the manuscript

- Theorems 8.1 and 8.2 now have complete proofs in Appendices A and B
  of the same PDF; the leaf-inflation lemma is included in Appendix B.
- In the cyclic proof, move the padding power across the reset first,
  and establish a nonnegative residual exponent before splitting.
  Seed width, span, threshold, recurrence and subsequent bounds account
  for the one local terminal per normalized rule.
- The conclusion no longer asserts the archived two-leaf AND/OR result.
  The older bilingual manuscripts and external proof supplement have
  been kept unchanged in `archive/pre-integral-appendix-2026-12-08/`.
- The AI declaration and human/author mathematical review are still
  pending; nothing was submitted.


## 2026-12-09 — abstract and introduction

- Abstract: the converse is stated as one direction followed by the
  per-typing characterization; polynomial is relative to presentation
  size and ordinary thickness; the technique sentence names consecutive
  intervals cancelling in a maximal subgroup of the minimal ideal.
- Introduction: informal definition of polynomial evidence and of the
  class-wide operator/learner scope before the Main Theorem (Theorem A
  previously referred to hypotheses "above" that were not stated);
  new Techniques and Organization paragraphs; clarified the
  cardinality/total-size paragraph. Title unchanged.
- Japanese edition synchronized; `check_alignment.py` re-pinned and
  PASS (41 labels, 23 bibliography entries, 68 refs, 31 displays).
  English 28 pages, Japanese 27 pages; no warnings. No theorem,
  proof or appendix changed. Nothing submitted.


## 2026-12-09 — repository links removed from the manuscript

- Removed the Reproducibility paragraph (two GitHub links to the
  verification record and regression script) from the English and
  Japanese manuscripts at the author's request. Data availability now
  states that no data were used. No mathematical text changed.


## 2026-12-09 — AI declaration aligned with TCS #1

- The AI declaration (English and Japanese) now uses the same minimal
  wording as the TCS #1 manuscript; the draft-stage "pending" sentence
  is removed. Policy: manuscripts do not link to GitHub.


## 2026-12-09 — factorization-forest citation

- Replaced the arXiv note (Kufleitner, arXiv:0710.5130) by the refereed
  MFCS 2008 paper (LNCS 5162, pp. 443-454), cited as Theorem 1. The
  paper's proof of Theorem 1 establishes height at most 3|S| (the
  sharper 3|S|-1 is deferred there to a journal version), which is the
  bound the manuscript uses. Its forests require nodes of degree at
  least three to have children of one idempotent image, as used in
  Section 7.3. English and Japanese synchronized.
