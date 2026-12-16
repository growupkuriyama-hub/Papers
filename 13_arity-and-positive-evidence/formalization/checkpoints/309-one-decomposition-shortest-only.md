# CP309 — current Lemma 5.6, shortest-only hypothesis

Lean now proves the current one-decomposition lemma under precisely
the relevant no-shortening assumption: no strict shortening made
from disjoint, ordinary shortest same-label subtree replacements
can keep the specified test. Arbitrary parse changes need not obey
that restriction.

Every equal-return record is interpreted on the actual prefix and
untouched suffix of the source interval. Marks are realized by a
certified shortest-only edit, including preservation of the suffix.
The exposed idempotent from the two powers proves that the unchanged
return factor lies outside the safe ideal. Last-return chunks,
single fixed-size blocks and the final remainder reconstruct the
original slot exactly. The already verified outside-ideal word
cover converts the non-short chunks to a fixed set of jointly
idempotent bases with uniformly bounded fringes. The finite counting
code allows the fresh identity in its set of possible marked
products; this loose constant does not change the stated O(1) count.

The positive-residue theorem remains the proof of distribution
and test preservation. The active shortest-slot estimate now
calls the revised decomposition and the revised short-pair
period bound. The earlier, stronger-premise version remains
available under its old name.

Focused warning-as-error build and four named axiom checks passed;
no sorryAx. Next: finalize the bilingual statement-to-proof map and
full package audit at the new source commit. No manuscript/PDF edits.
