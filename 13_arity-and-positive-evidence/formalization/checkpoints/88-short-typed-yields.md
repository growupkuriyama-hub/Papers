# Checkpoint 88: exact bound on shortest typed yields

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- A.4: finite minima in length, then node count, eliminate repeated
  nonterminal/type labels on a path. Heavy leaf paths come with a
  valid antichain-replay certificate. Exact width accounting proves
  the stated `(|beta| + C*h*H)*tau_bar` bound.
- A.5: instantiate maxima of literal RHS lengths and their sum.
  Verify both the normalized individual-representative bound and
  the exact BUNF typed-thickness bound. Simple original paths,
  literal suffix contexts and the designated-context witness-set
  proof are all explicitly constructed.
- Next: finish the typed/retained exterior, exact counts for the
  normalized table, and combine them into the stated witness-set cost.
