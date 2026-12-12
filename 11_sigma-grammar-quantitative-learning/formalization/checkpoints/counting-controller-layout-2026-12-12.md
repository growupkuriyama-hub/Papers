# Finite and log-width controller for inductive counting

The previous checkpoint defined executable indexed transitions over natural
registers. This checkpoint verifies the capacities on every transition that
does not reject, including branches that later fail. In particular, the
candidate, count and round counters cannot wrap around or be reused outside
their valid scopes.

- `restrict_forget` and `restrict_run_iff`: restricting a code to a
  preserved invariant commutes with local steps and whole branches.
- `nonreach_safe`: exact scan, walk, round, and layer register bounds.
- `control_roundtrip`: an injective fixed-shape layout, replacing every
  natural counter with a `Fin (N+1)` cell. The code rejects malformed
  layouts and is step-for-step equivalent on encoded states.
- `controller_bits`: a layout for an N-vertex graph fits in
  13b+17 bits for N <= 2^b. `uniform_counting_controller_bits` also
  admits the current choice in uniformly logarithmic-width space.
- `standard_nonacceptance_iff_layout_run`: for a fixed source program with
  a supplied space bound on accepting branches, the controller accepts
  exactly when the unrestricted source does not.

The bit bound counts the controller plus the current choice as stated,
not the execution scratch of all primitive operations. The packed
source-program graph is supplied by the local edge evaluator (see
`WorkTapePacked` and `WorkTapeCounting`); neither the graph nor a list
of proof choices is stored by the controller. Compilation of the indexed
arithmetic and graph accesses to a single fixed binary head-motion program
remains separate. Paper and PDFs are unchanged.
