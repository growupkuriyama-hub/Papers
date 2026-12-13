# 65: Exact sorted sample charge and text transfer

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #543.

- `SortedLearningLaw` proves compatibility of typed distribution
  with an operation by replacing one input at a time in an induced
  context. No compatibility of the data reduction with the
  operation is assumed.
- `selected_characteristic` proves the witness argument in
  Proposition 7.1 for a finite annotated presentation. It works for
  any selection of starts and rules that passes the tests and
  contains these chosen starts and rules. Actual derivations are
  replayed even when the chosen names coincide. The samples need
  not contain representatives already derived by their label.
- `witness_count` and `witness_length_cost` count the image of the
  two tables, using the precise bound with
  `a₀+b₀+max(1,r_G)*U` and the stipulated length-plus-one cost.
- `OperatorTexts` checks Lemma 7.6: the sample forces inclusion
  without a presentation of the comparison language; the actual
  grammar output stabilizes; and a listing followed by the first
  repetition of a cheapest sample member is a semantic lock with
  exactly the claimed additional cost. It uses the proven vendored
  trigger machine without modifying its source. Boolean membership
  of the underlying operator is an input to this abstract lemma.

Next: instantiate the induced context law with good MCFG tuple
operations, then implement the ordinary and reduced finite
enumerations and their membership/cost claims. The full evidence
theorem is still partial. The manuscript, PDFs, and vendored P11
sources were not changed.
