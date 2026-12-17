# Self-referee report (Claude, same session; NOT independent) — 2026-12-07

Reference standard: the types of criticism raised by R1/R2 on TCS #1 (TCS-D-26-00494) and the referee report on
paper 10 (branch 10/claude-referee-2026-12-06).

## Correctness (evidence: full proofs written; two errors found and fixed during the session)
- Core shortening (thm:shorten) is a careful transcription; lexicographic minimality handles zero costs. Low risk.
- thm:charsample: contexts now function representations; SUB/CON/FUN containment is an assumption (Yoshinaka's
  Assumption 3 form). Medium-low risk. The equivalence with Sigma^h is argued in a paragraph, not a formal proof.
- prop:lg-kappa: new counting with clusters; the Rees-coordinate computation is standard. Medium risk until audited.
- thm:cftg-poly: pattern lemma + Mirsky + two cases. Medium risk; the antichain case expands non-Gamma symbols into
  contexts (needs that every element of B_j is realised by some context -- true by definition of B_j).
- thm:dichotomy: short; (iii)=>(ii) uses that a power of a bijective translation is the identity. Low risk.
- prop:empty, prop:cftg-exp: checked finitely for n<=8.
Rating: plausible, not verified independently.

## Originality
- Sections 3-4 largely transcribe paper 10 and Yoshinaka 2015 (stated as such). Without Sections 5.2 (LG kappa) and 6
  the paper would duplicate paper 10 => NO-GO. With them: modest but real.
- Overlap risk with 02-v3 (CFG LG) and 02-v4 (MCFG LG): bounds of the same shape; our proof is new for f=1/abelian,
  but for f>=2 nonabelian it reuses the 02-v4 block lemma. Must be declared prominently (done in text).

## Generality / depth
- Covers RTG, CFG, MCFG, simple CFTG uniformly; the CFTG dichotomy is the deepest part. Lower-bound side remains
  presentation-level (typed thickness); no new learning-level lower bound. A referee will ask for it (R2-type
  "why should we care about tau?"). Example ex:detour partly answers by showing the gap tau vs tau_rep.

## Significance for mathematical linguistics
- Simple CFTGs are a mildly context-sensitive tree formalism; the result says which finite feature systems (observers)
  remain cheap to learn when grammars may pass contexts: those whose feature updates are reversible. This is a clean
  message but its linguistic relevance is not argued in the draft.

## Presentation
- 21 pages; notation mostly disjoint (alpha/beta congruences, theta thickness). Remaining risks: many forward
  references to paper 10 sections (unpublished manuscript), cites to the author's compendium (unpublished).
- R1.2-type metavariable reuse: M (monoid) vs M_S vs M_{G,f} vs M_t^xi; A (carrier) vs A_k. Should be renamed.

## Reproducibility
- Two scripts with fixed seeds and logs. Finite checks are not proofs (stated).

## Verdict: REVISE (not AUTHOR-REVIEW-CANDIDATE yet)
Reasons: (1) no independent audit of the two new proofs; (2) dependence on two unpublished manuscripts of the author
(papers 10 and 02-v4) for cited lemmas; (3) symbol overloading; (4) learning-level lower bound for CFTG missing.
