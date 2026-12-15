# 277 — Stage 9 bilingual Boolean-emptiness correspondence

English TeX Git blob: 8726da5257d59eb779168ad9c07fa6a7af413762; Japanese TeX Git blob: 75a45e1e91ff013654e0185fd45b3bd35086afbc.
Re-read both current comparison sections, including the new shorter
closure-based proof of Corollary 8.1 (the old coverage table says 8.2).
The existing development provides a constructive proof of the stated
decision problem. It uses an equivalent concrete automaton/product
construction rather than formalizing the bibliography's general closure
or Presburger results wholesale.

| Present argument | Verified interface | Difference in realization |
| --- | --- | --- |
| One common typing; normal form preserves the entire membership vector | `BooleanTypingProduct.product_subTwo`, `imageTyping_onto`, `familyNormalize_membership` | Common tuple of types and restriction to its image are both available. |
| Cover the normal forms by positive bounded expressions; test the cover without adding false witnesses | `BooleanEffectiveCover.normalize_in_cover`, `BooleanDecision.boolean_decision_exact` | Uses one effective super-expression containing the bounded cover. Every exponent vector still spells an actual word. |
| Mark blocks, respect the original letters, and intersect with the ordered block language | `BooleanExponentCFG.productGrammar`, `product_language`, and `BooleanAnnotatedSemantics` | Compiles a letter-preserving decoration and finite-run grammar product. It counts one block completion per block instead of one first-position mark; they agree on each completed block. |
| Project to the exponent coordinates and produce semilinear data | `exponent_cfg_exact`, `BooleanExponentParikh.exponent_codes_exact`, `BooleanRoster.computed_codes_exact` | Uses the Parikh shadow and effective roster construction; the equivalence is for each vector, not just each word with a unique factorization. |
| Handle epsilon separately, arbitrary Boolean predicates, inclusion and equivalence | `BooleanNonzeroVectors.positive_codes_exact`, `BooleanDecision.boolean_empty_exact`, `BooleanDecisionCorollaries` | The finite carry automaton implements Boolean existence directly, in place of an appeal to a general Presburger decision procedure. |

Same hypotheses in English and Japanese: common alphabet, finite list of
good presentations, and individual supplied two-hole typings. Finite
alphabet/nonterminal rosters represent finite inputs. In the formal
representation the positive grammar is accompanied by its epsilon bit
rather than encoding epsilon as a positive component. There is no
fixed fan-out, rank, thickness, or time-complexity requirement here.
The formal decision permits the empty index family too; only the
manuscript's nonempty-list case is claimed.

This records source-to-proof correspondence, not a new proof or a
claim that the full fresh Stage 9 build has finished. The fixed-cap
grammar expansion and the native operator transfer remain separate.
