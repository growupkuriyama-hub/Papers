# Checkpoint 228: use the ordered graft in the full diagonal proof

Replace the formerly independent inductive proof of a usable batch
in `DiagonalSites.actual_batch` by the single ordered witness
from checkpoint 225. The original conclusion is unchanged.

The call builds a nonempty full batch from actual guarded parse
sites. It instantiates the distributional commutation premise
using only the realized minimum and observed adjacent distances.
The new implementation feeds the identical span, collected type,
strict shrinkage, and semantic form into the next steps. Thus the
whole existing minimum-image, comparison and degree-eight chain
now uses the Stage-5 proof, rather than proving just the isolated
Step-4 lemma alongside the legacy chain.
