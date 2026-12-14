# Checkpoint 73: reduced learner on sparse presentations

Manuscript eba36a2d71f91c1d87789194d2d67562c5e8165f; full checked base #551.

* Reduce each fixed context word and name component using contextual congruence. Types, lengths, and positive gaps are retained. Then normalize the whole witness words; no concatenation law is assumed.
* At a fixed cap or without a cap, the actual compiler replays original target derivations when the source is sparse. The maximum datum length bounds every sparse source rank for the uncapped search by child positivity and successful marked uses.
* The same finite sample belongs to the fixed bounded regular range. Verified the minimum of annotated count and regular growth; exact length and length-plus-one cost; optional empty datum; grammar stabilization, locks, and forced inclusion.
* Local sparse transformation groups maximal nonempty literal blocks, assigns distinct fresh ids even when the words coincide, preserves the old variables and literal lengths, and introduces no new adjacency of old variables. At most f*r+f new blocks. A true auxiliary fan-out-one grammar derives exactly each block with letter leaves and binary concatenation, and each subprogram rule occurs in its 2|w|-1-node derivation.
* Remaining: assemble these local components into a finite sparse presentation of each general source, prove projection/replay, size and marked thickness preservation. Fixed-rank end-to-end implementation time is still open.

Target build and smoke passed; full standalone audit required before main.
