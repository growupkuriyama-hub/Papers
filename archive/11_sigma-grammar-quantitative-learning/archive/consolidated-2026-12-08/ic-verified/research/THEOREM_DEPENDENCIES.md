# THEOREM DEPENDENCIES

- lem:additive -> thm:shorten -> thm:congruence -> cor:layered
- prop:abelian, prop:cancellative, prop:rowgroup -> (relative kappa) -> cor:layered
- prop:rowgroup(iii) -> EXTERNAL: 02-v4 lem:block-replacement (author's unpublished compendium)
- lem:distcong -> prop:sound -> thm:charsample -> cor:sample-poly
- thm:cfg <- EXTERNAL paper 10 thm:semigroups (4)=>(2) chain + lem:emptiness + prop:abelian + thm:congruence
- thm:mcfg <- same chain (componentwise) + prop:rowgroup(i)/(iii) + prop:abelian
- thm:cftg-poly <- lem:pattern + paper 10 Sec 3.2 (word form, conjugation identity) + Mirsky 1971 + thm:shorten
- prop:cftg-exp <- prop:lift-minimal + standard semigroup facts (LG iff idempotents in minimal ideal)
- No result assumes acceptance of TCS #1 or of paper 10; paper 10 results used are re-provable from its text (cited).


## Round 2

- thm:comb-evidence: direct guarded-RTG shortening, thm:charsample (RTG), self-contained factor proof, type filter, exclusion. The construction is attributed to the bracketed word precedent; no external prior result is a proof dependency.
- thm:local-chains: pattern, Rees coordinates, finite local-group facts and conjugated differences. cor:three-state-lift additionally uses the established non-LG doubling construction and common-kernel/image criteria. Neither depends on 02-v4's block lemma.
- prop:switch-decision: finite pattern algebra and capped weighted reachability; independent of all shortening claims except interpretation of restricted bases.

- thm:projected-images and cor:five-state-lift: finite-semigroup minimum ideal, exact block sections, fixed-image chain/antichain bounds. Not dependent on the 2/3-state computation or the MCFG block lemma.

- prop:compressed-evidence: only characteristic coverage and the productive typed derivation order by occurrence count; no additive size or time bound.
- lem:standalone-block: common pattern, finite Ramsey, owner order regions, prefix boundary states; recovers the existence bound used for noncommutative MCFG without relying on another manuscript for the proof.
