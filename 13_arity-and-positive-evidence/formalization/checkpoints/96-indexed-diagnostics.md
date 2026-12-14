# Checkpoint 96: indexed logspace diagnostic, positional covers and forest cutoff

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- **Proposition 9.1, positive side.** Number the finite controller
  states computably by products and sums of ordinals, then layer and
  clock the transition graph. An indexed run accepts exactly when
  the clocked graph reaches its success vertex. The existing
  transformation-table emitter converts nonreachability into the
  positive condition. On a bounded ordinary binary work-tape source,
  the counted controller accepts source nonacceptance, so the full
  emitted table satisfies the positive condition exactly on the
  source's accepting inputs. The emitter has an explicit logarithmic
  register bound and computes individual cells without materializing
  the graph. For membership, run the checked inductive-counting
  controller on the original transformation table's ordinal DAG.
  The controller is exact and its accepting replay is polynomially
  bounded; its state, choice and local edge-emitter registers fit
  within `210*l+100` bits when `n+m+2 <= 2^l`.
  The remaining standard-tape issue is physical realization of the
  local virtual-input access, not the polarity, graph semantics, or
  indexed counting proof.
- **Lemma 4.5.** Expanding an aligned derivation frame to literal and
  replacement spans reconstructs both old and new words. The original
  positions in disjoint replacement spans have cardinality equal to
  the exact length debit plus inserted mass. If aligned resets have
  equal records and equal inserted mass and one cover contains the
  other, the actual original-position sets are equal.
- **Lemma 5.7.** The exact optional cutoff now follows in Lean from an
  ordered factorization tree of height at most `3*|T|²`. A too-long
  interval forces a node of large fanout, and its first `2*|T|!+1`
  equal-idempotent children furnish the shortening. The cited
  Kufleitner height theorem is an explicit premise of this numerical
  refinement; the unconditional constant-width theorem continues to
  use the independently verified finite Ramsey argument.

Reuse: the 19 local sources in `P13/LogspaceRuntime/` are from
Paper 11 at `6708787b9782bebefcc732a637892b41d2751224` (imports
adjusted only). They are outside the immutable 211-file local `P11/`
snapshot. No sibling path is required by Lake; no Paper 11 material in
its original directory, manuscript or PDF was modified.

Verification: Lean 4.19 warning-as-error build, 91 smoke files,
1346 axiom queries, and all 211 snapshot byte hashes passed.
