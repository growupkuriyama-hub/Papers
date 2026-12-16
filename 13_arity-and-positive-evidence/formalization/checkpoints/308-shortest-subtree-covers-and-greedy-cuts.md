# CP308 — exact finite cuts and ordinary cover choices

Current Lemma 5.6. `ordinary_factor_short` builds the actual cut
frontier with minimum-length same-label after-yields, not merely
witnesses of length at most the grammar thickness. With a certified
chain, `ShortChain.selection` realizes every clean or marked
product by disjoint original subtree edits. Every marked selection
strictly shortens the interval. `optimal_chain` and `clean_factor`
reconcile those products with consecutive tape slices.

`greedy_record_cuts` proves the last-return partition. Each group
has at most one return interval plus one ordinary block. The
starting record is erased from the available finite pool, so
there are at most as many groups as records. Zero-length return
intervals contribute no letters.

Five named warning-as-error/axiom checks passed, no sorryAx. These
modules are compiled by the focused smoke file; aggregate imports
can be registered with the assembled theorem. Next: certify equal
returns on concrete tapes and connect the partition to the fixed
jointly idempotent bases. No manuscript/PDF changes.
