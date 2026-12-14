# Checkpoint 237: consecutive batches of the Stage 5 continuation

Latest manuscript source 44a86c4a, incorporating PR #723 in both languages.
For the degree and period sections, the existing comparison was re-run:
nine theorem/lemma statements in each language are unchanged. The
comparison section containing Proposition 9.2 is unchanged. The
introduction's new regular-test motivation does not replace a theorem.

For Appendix C.1, Step 4, `consecutive_collect` verifies precisely the
new left-to-right product with the first whole piece retained and each
later factor of the form `w * a^(d-p)`. It only uses commutation at
actual observed distances p and d, never at d-p. The new literal
`consecutive_batch_type` checks the type using both absorption assumptions
on the monoid morphism. `consecutive_batch_exact_debit` checks the
positive total saving from the literal product, without assuming that
distribution equivalence preserves length.

The base and one-step bound are proved generically; a finite example
with two unequal lengths tests literal order and exact savings.
Deriving the actual parse-replay cut schedule from the displayed sites
and connecting the unified short-change bound after Lemma 5.5 remain
to be checked in the new proof route. The existing verification of the
unchanged conclusion via the older proof is retained.

Verification: module build and its literal-word smoke passed, including
unequal lengths and the empty suffix. Three named proofs audited with no
sorryAx; all 211 older source snapshot hashes match.
