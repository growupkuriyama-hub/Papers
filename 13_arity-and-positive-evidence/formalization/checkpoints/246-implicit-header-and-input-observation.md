# Checkpoint 246: physical header arithmetic and original input lookup

The manuscript target remains `423ea732`, PDFs `eb465df1`. Paper 13
only; no manuscript, PDF or Paper 11 change.

* `ImplicitGraphHeader.lean`: starting from physically stored
  configuration radices N+2, k+1 and 2^(k+1), and the source program's
  fixed control count and initial state, `implicit_header_first`
  physically computes the packed configuration count S, the two S²
  DFA dimensions, one-bit input width, exact starting configuration in
  layer zero, and output-ordinal zero. All intermediate arithmetic is
  shown to fit the prepared bank. No materialized configuration
  graph is provided. This stage does **not** yet supply its input
  registers from the blank tape.
* `ImplicitGraphObservation.lean`: `tagged_observation_first` reads
  the original input at the decoded head address, even when the
  initial physical head is elsewhere. The symbol (both end markers
  included) survives in control while both heads are restored to the
  query's left-end/first-data-cell alignment. Only the prescribed
  scratch column can change. The debit counts copy, seek, rewind
  and the handoff.
* Executable targeted tests used an empty original tape for a
  prepared header with configuration count 10, 100 graph vertices
  and starting ordinal 6, and checked rejection of an incorrect
  expected ordinal. The lookup tests exercised all four observations,
  restored heads and preserved registers, and rejected a wrong
  expected symbol. These are regressions, not proof assumptions.
  Exact named Lean audits are in `Audit.lean`.
  
The test of a non-idle local edge still needs the finite action check
and branch composition. The width-dependent blank preparation needs
to combine the existing blank allocator, true input length,
`bitLengthPhase`, register power from checkpoint 244 and this prepared
header. Retain its invariant across the protected graph record calls.
The two external complexity premises of Proposition 9.2 remain open.
