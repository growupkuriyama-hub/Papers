# SOURCES

| source | exact item | how checked | known result | what 11 adds |
|---|---|---|---|---|
| Paper 10 main.tex, main 7b0a05c, blob 003f45ea | thm:A, thm:cancel, thm:congruence, thm:abelian, cor:solvable, lem:groupword, thm:cancellative, cor:mixed, thm:charsample, thm:conj, thm:semigroups (lines 395-1470) | read in full in this session | RTG shortening (C=1), layers, char. sample bound, conjunctive lower bound, LG semigroup chain | many-sorted form, costs (incl. 0), compound types B^+, row-group layers, tau_rep, lift to CFTG |
| Paper 10 referee report, branch 10/claude-referee-2026-12-06 (6a626f7) | M1 Fernau equivalence, M2 theta-relative polynomiality, M3 telltale folklore, M4 relation to #1/#2 | read (first 150 lines) | — | conventions followed: theta-relative bounds stated as such; set-driven vs locking sequences separated |
| Yoshinaka 2015, MoL, W15-2308 | Sec 2 (signature, contexts as function representations, identity context for O*), Assumptions 1-3 (Sec 4), Algorithm 1, Lemmas 2-3, |D*| <= |P*|+|N*| (Sec 6.1), Thm 1; Sec 7 restricted enumeration; Sec 8 finer signatures (O* kept as one sort in Example 4; no proof of substitutability transfer on the page); Sec 9 partial signatures | PDF fetched through WebFetch (small-model summary, two queries); not read line by line | count bound, qualitative identification | total size; forgetting operations for split observed sort |
| 02-v4 compendium main.tex (main 7b0a05c) | thm:A (LG all fan-outs, O(||G||^2 theta) data), def:block-family, lem:block-replacement constants M_{G,f}, lem:heavy-node-count, Def standard/good MCFG | read statements and proof of heavy-node lemma; block lemma proof NOT re-verified | LG upper bound at every fan-out | uniform layered reorganisation; eps-component counterexample |
| 02-v3 main.tex abstract | LG pseudovariety classification CFG; U_1 isolated letter polynomial | abstract only | | used only as known contrast |
| arXiv:2605.11644 | public version of 02 v1 | NOT read in this session; public vs internal content not compared | | cited as "partly in" |
| Fernau 2003, 2007; Kasprzik-Yoshinaka 2011; CKKY 2016; Clark-Eyraud 2007; Yoshinaka 2008, 2011; de la Higuera 1997; EHY 2016; Angluin 1980; Mirsky 1971 | bibliographic data copied from papers 10 / 02-v4 bibliographies | originals NOT re-read in this session | | cited only for standard facts |

Not done: Clark-Yoshinaka 2014 and recent (2024-2026) literature search on quantitative distributional learning; no priority claim is made.
| Kepser-Rogers 2011, JoLLI 20:361-384 | non-strict TAG = monadic linear CFTG (tree languages) | web search abstracts only (2026-12-07) | known | linguistic motivation for sec:cftg |

Additional Round 2: [Kasprzik–Yoshinaka (2011) publisher page](https://link.springer.com/chapter/10.1007/978-3-642-24412-4_31), abstract and bibliographic data checked; full subscription text not audited. [Clark–Kanazawa–Kobele–Yoshinaka author version](https://makotokanazawa.ws.hosei.ac.jp/publications/fi_submission_revised.pdf), abstract and introduction checked: nonlinear extraction complexity is different from the necessary size of a positive input itself under fixed typing. Yoshinaka's Assumptions 1–3 ask for polynomial time; our finite-enumeration argument is only for computability except where the paper explicitly supplies a time analysis.

- [Lohrey, Maneth and Schmidt-Schauß (2012), JCSS 78:1651–1669](https://www.sciencedirect.com/science/article/pii/S0022000012000888): original article on linear straight-line context-free tree grammar compression and monadic reduction, not a characteristic-sample result. C1 uses elementary acyclic typed representative gates; no algorithm from that paper is used.
- 02-v4 compendium pinned blob 079d3cf6d30e74409992fd38ba69583361e59295: audited the exact at-most-f-lines/blocks hypotheses and the ordered prefix-product argument; new Appendix A proof uses Ramsey rather than its sharper order-homogenization lemma.

**Full-source follow-up (2026-12-07).** The earlier limitation to the
abstract of Kasprzik–Yoshinaka (2011) is resolved. Its published chapter
and seven further references were checked against the manuscript.
See [Reference Reader 13 audit](REFERENCE_READER_13_AUDIT.md) for the
locators, comparison, and regression checks. Source PDF bundle not archived.
