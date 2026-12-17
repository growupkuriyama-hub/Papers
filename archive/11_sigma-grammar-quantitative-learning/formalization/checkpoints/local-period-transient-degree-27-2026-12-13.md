# Direct transient representatives using the new local-period lemma

The last-return decomposition on the source's fixed-width blocks
returns at most twice the number of prefix types many nonempty pieces.
Each nonempty jump has an idempotent power staying outside the minimal
ideal because it fixes its starting transient prefix; (F) forces it to
be pure. Singleton blocks and the short final raw suffix are left alone.

The new local period lemma is applied directly to each original factor,
even if it is not a subtree yield. No earlier shortening modifies the
source parse used for a later bound. Combining the type-preserving and
distribution-preserving replacements gives
`transient_representative_by_local_period` with the explicit
`transientCost`; the reachability witness justifies replacing the
initial parse with its extremal same-type parse.

Next: use this theorem as the outside hypothesis of `minimum_reduction`,
then transfer the bound through positive normalization and the two extra
evidence factors to close exponent 30. The old general NL=coNL extension
is separate.

Validation: full P11 build, 139 warning-as-error smoke files, and full axiom audit with no `sorryAx`.
