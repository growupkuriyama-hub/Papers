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
