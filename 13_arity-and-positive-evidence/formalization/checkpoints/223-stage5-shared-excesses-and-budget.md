# Checkpoint 223: shared rule excesses and a polynomial debit

Stage 5, Corollary 8.1 and Lemma 2.4(b). English/Japanese manuscript
sources unchanged. The roster is explicitly supplied, with exact
membership and no duplicate rules; no noncomputable set enumeration
enters the executable metered path.

`meteredBatchThickness` runs one unmarked chart, caches one
(delta(pi)) per original rule, builds the unary dependency list
from these same records, runs one distance chart, and reduces a
maximum from the same cached (delta)'s. The value agrees with
checkpoint 222 and is used by `stage5SharedInclusion`.
`metered_batch_charge` bounds its explicit operation debit by
[
  (g+1+g(1+g(1+g(2g+4))))+
  (g+1+g(1+g(1+6(g+1))))+8+20g .
]
The two summands are the independently checked dense min-plus
charts. The last term is the chosen rule-roster preparation and
maximum debit. This is an operation-count model, not a claim
about measured wall-clock time or a bit charge of one for addition.
At most (g) original weighted rules, at most (g+1) unary
distance rules, and at most (g) rows per chart are used.

The bit-width proof covers every finite unmarked chart entry and
every finite dependency entry at every computed height, every
stored rule excess, and the final marked lookup. In particular
the cost bit widths are polynomial in (g), without expanding
the words. The named regression executes the complete shared
chart on the productive zero-cycle grammar of checkpoint 222.

The prior long clean rebuild and suite check completed with 203
regression files and 2,372 inspected declarations in its audit,
with no admitted proof. This checkpoint adds its own focused
suite and named axiom checks.
