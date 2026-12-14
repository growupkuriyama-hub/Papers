# Checkpoint 239: current Appendix C.1 coupled to both evidence bounds

Source remains `ed4ea097`, bilingual PDF refresh at `e71f91d5`. This
changes only the internal formalization. It replaces the earlier
end-padded batch caller; that checked route is retained in its own files.

1. `consecutive_actual_batch` uses the source site's real guard frame,
   the least distance observed between source sites, and the actual
   source-site commutation theorem. It returns a parse change, not a
   bare equivalent word. The actual spelling, type and length
   certificate is the one proved in checkpoint 238.
2. `consecutive_minimal_rank` obtains the minimum-ideal assertion from
   the first full consecutive batch by a strictly shorter real graft
   in the shortest typed source. The untouched interval is a positive
   power of the idempotent; the new type is exactly the common suffix's.
   Thus the minimum-image floor is derived, not a premise about the
   selected families.
3. `consecutive_family_exchange` uses exactly `(n-1)/(m+1)` available
   batches from `n` starts. It keeps at least half by original width
   `W`, and charges each actual replacement at most `W * |A|`. The
   shifted point is inside the original interval because `m*d>0`.
   The minimum-ideal theorem supplies the ambient image floor for
   every actual aligned nonempty change passed to the common bound.
4. `diagonal_power_bound` now calls this new family. The previous
   numerical majorant still works because, on the dense branch,
   the old number of batches cannot exceed the new number. The unused
   small-count branch is unchanged. The statements and explicit
   constants of the representative theorem and degree-eight and
   degree-eleven evidence theorems are unchanged.

The affected chain built through `P13.DiagonalDegreeEight`. Six focused
regressions passed, including a case where the consecutive grouping
fits two batches but the earlier grouping fits one. Eight named proofs
were audited (no `sorryAx`); all 211 immutable source snapshots match.
This closes the latest mathematical proof-route change in Appendix C.1.
It does not establish a new full clean-suite pass or independently
formalize the previously isolated standard complexity premises in
Proposition 9.2.
