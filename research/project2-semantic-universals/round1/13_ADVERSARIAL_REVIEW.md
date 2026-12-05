# 13 — Adversarial self-review (NOT an independent review)

This review was written by the same agent that produced the work, with the same information. It is not independent in the sense of the brief. Independent elements: only the numerical checks that compute the same quantities by a different method (convolution vs closed form for W3; full two-count Bayes observer vs ratio-observer limit for W1).

## Weaknesses, in order of severity

1. **The parity explanation is conditional on an interface hypothesis.** Parity of a large set is perfectly verifiable by exact counting. W only says it is not ANS-verifiable. If simple determiners may be counting-verified (numerals are), W explains nothing. A referee will say: "you replaced 'parity is unnatural' by 'determiners must be ANS-verified', which is the same claim one level down". Partial answer: the ANS-interface hypothesis has independent support for *most* (Lidz, Pietroski, Halberda; Deschamps et al. 2015), but not as a constraint on *possible* determiners.
2. **The CQE layer is assumed by the observation.** W cannot speak to CON, QUANT, EXT. The headline "Weber explains X" must never be read as covering those.
3. **Scene prior dependence.** Boundary costs scale with g(p). With natural scene statistics skewed toward small proportions, the ranking of *most* vs *at least 10%* can change. We used uniform g; no ecological estimate of g was attempted.
4. **Novelty is "not found", not "established".** Literature was read through an automated extractor; key originals (Tiede 1999, van Benthem 1986, Westerståhl 1984, Hunter & Lidz 2013, Pietroski et al. 2009, Odic et al.) were not opened. Psychophysics papers may contain the boundary law under another name (it is the standard expected error of a thresholded noisy log-ratio).
5. **B1–B3 are elementary.** Their value is as dissociations; a referee may call B2 and B3 obvious. B1(iii) relies on closure hypotheses ("column-tail cuts") that are natural for FO/Presburger classes but are hypotheses.
6. **Pre-registration partly failed.** H1 (finite-n threshold) failed; H3's MDL clause failed, removing the edge/center pair as a discriminating test; two harness/bug fixes were needed (recorded in 10).
7. **E6 is our DSL**, pruned at sizes 14–15; MDL claims for *center* are lower bounds (≥ 14).
8. **No human data re-analysis.** OSF data could not be reached from the workspace; all 2026 numbers are reported values (two extraction passes).
9. **Ratio observer.** W1 is proved for the ratio observer; for the full two-count observer we only have numerics showing the same limit.
10. **Smooth ⇒ MON.** A1/C5 assume smoothness, which already contains MON; C5 is a classification within the universal class, not an explanation of it.

## Checks performed
- Every theorem's proof was re-read against its statement once (self-check); one error was found and fixed (A1: intercepts β_r are rational, not integers — *most* has β = 1/2 on odd rows).
- W1's statement was corrected to row-mixture priors after noticing that Q_alt has no single-row density profile.
- An overstated table entry (08, *even* without mod-2 "unattainable" attributed to E6) was corrected to an argument.
