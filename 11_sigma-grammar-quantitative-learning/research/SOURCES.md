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

## Round 2

- Yoshinaka (2015), [ACL original](https://aclanthology.org/W15-2308.pdf), §§2, 4, 6.1 and 8: checked function-representation convention, effectively enumerable SUB/CON/FUN, Algorithm 1, the two witness families in Lemma 3, and signature dependence. The new bound concerns total observed nodes with distribution-equivalent representatives, not the cardinality or qualitative algorithm.
- Fernau (2007), [Numdam original](https://www.numdam.org/article/ITA_2007__41_4_351_0.pdf): scope is regular tree languages distinguished by functions, not a bound in the size of a monadic simple-CFTG presentation.
- Kasprzik–Yoshinaka (2011), ALT pp. 398–412: bibliographic information and abstract checked; full proof not re-audited from a freely available copy in this pass. Do not infer their exact quantitative scope from the abstract alone.
- Paper 02-v3, pinned 7b0a05c0ae2e194cf2a255ec232ef69a8a55ea7d, prop:three-letter-family, app:three-letter: original stack exchange and individual target inclusion audited; add ε and the second-order hole roles in Round 2. Manuscript proof uses separate opening/closing symbols to give a shorter self-contained parser argument.
