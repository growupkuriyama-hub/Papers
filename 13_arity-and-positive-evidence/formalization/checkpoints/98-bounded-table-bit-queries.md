# Checkpoint 98: bounded physical transition-table bit queries

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The physically compiled source input seek preserves the right
  delimiter at all times. A checked finite control invariant forbids
  crossing it even during a partial four-operation compiler packet.
  The precise prefix-space bound applies to every trace starting
  from the prepared address, and the correct observation preserves
  every position outside the register.
- The actual read-only transition input is a bit tape in row-major
  format. A local indexed query reconstructs precisely the original
  state code, including the zero-width one-state case. Each
  virtual diagnostic DAG edge depends only on at most `2m+2`
  transformation cells or `(2m+2)*w` bits, where `m` is alphabet
  size and `w` is the width of a state code.
- The physical bit query no longer takes a precomputed address. A
  single compiled program uses an eight-column bank to calculate
  `a*w+j+1`, then `p*(m*w)+(a*w+j+1)`; it seeks to the result and
  reports exactly that input bit. It has the stated all-prefix
  binary cell cap and preserves every non-scratch column. Tests run
  the actual binary program on positive and negative table bits.
- The address-preloading case remains useful for packed source
  transitions (which need one original-input observation). To
  complete the standard-machine statement one still needs the
  physical outer controller, including the source's packed
  successor arithmetic and the sequencing that requests successive
  table reads. The indexed acceptance and reduction proofs do not
  depend on finishing those implementations.

Reuse: 17 local files in `P13/PhysicalTableRead/` are from Paper 11
at `6708787b9782bebefcc732a637892b41d2751224`, with import paths
adjusted only. The immutable vendor snapshot, Paper 11 and the
current paper's manuscript/PDF are unchanged.

Verification: Lean 4.19 warning-as-error build, 93 smoke files,
1384 axiom queries, and all 211 immutable snapshot hashes passed.
