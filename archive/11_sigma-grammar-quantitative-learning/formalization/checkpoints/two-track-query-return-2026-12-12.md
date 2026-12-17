# Exact bounded continuation after a matrix query

The observed data bit now selects the continuation's control.
Both heads and the resulting bank are handed off unchanged. The
callee ignores choices, while the caller retains its own arbitrary
finite choice alphabet.

- `bounded_compile_from_iff`: arbitrary physical accepting words from
  an aligned configuration, including partial packets, project to
  actual bounded source runs.
- `compiled_deterministic_call_iff`: a witness for a genuine bounded
  first exit determines the unique return; it also rules out direct
  acceptance before the return. This argument does not require
  every control in the callee table to lack an accept instruction.
- `compiled_query_call_iff`: exact bounded acceptance iff the caller
  accepts with the true data bit, output bank, and correct head
  positions. Works from a prepared bank at an arbitrary input head.
- Regressions cover both bit-controlled continuations, both matching
  and nonmatching caller tests, and a choice that forces rejection.

Next: load graph parameters from the actual encoded input, adjust
query addresses for the input prefix, and compile the ordered
counting loop. This is an exact call/return theorem for one query,
not a proof of the complete counting machine. No manuscript or PDF
changes.
