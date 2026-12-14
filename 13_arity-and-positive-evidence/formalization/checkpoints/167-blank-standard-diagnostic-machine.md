# Checkpoint 167: a fixed blank-start diagnostic with space enforced

Manuscript source `e6851d8f`; no manuscript changes.

- `standardDiagnosticMachine` runs the actual deterministic blank
  allocator, plants the verified fence on its returned bank, then
  resumes the exact original binary diagnostic behind that fence.
  Its ordinary, unrestricted accepting language is identical to the
  bounded verifier's exact raw-input language.
- `standard_diagnostic_all_branches` bounds every prefix of every
  choice sequence from blank, including malformed inputs and failed
  guesses. The work-bit bound is
  `4608*Length.width inputLength+11780`, measuring visited cells,
  not just the maximum index.
- `standard_diagnostic_polynomial_witness` derives a polynomial
  successful-witness length from the finite configuration graph.
  This does not assert that every unsuccessful branch halts.
- The regular and delayed-start forms of the printed reduction land in
  this unrestricted machine with the exact emptiness polarity. Lean
  regression instances include an accepting canonical output from an
  empty-language DFA and rejection of empty raw input.

Remaining for complete Proposition 9.2: realize the source-side,
write-only physical output of the reduction with logarithmic space.
The computation of a local output bit alone is not that transducer.
