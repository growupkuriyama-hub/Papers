# 68: Executable local searches for ordinary and reduced rule tests

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #546.

- `TemplateValidation` returns an actual well-formed ordered,
  non-adjacent template from raw rows. The separation check is
  local and executable; both acceptance and rejection are tested
  with the same two variable occurrences.
- `TupleRuleTests` executes the common-context test over explicit
  finite names, ordered child choices and positive-gap contexts.
  Its exact membership theorem includes both membership checks
  after the whole-word reduction, and equality of the two types.
- Ordinary tests need not enumerate all letter strings of the
  datum length. Each literal block is an actual substring of one
  observed sentence. The lossless block-and-variable encoding
  has at most (f r+f) block slots across all rows, and the
  candidate row and name tables have polynomial bounds at fixed
  fan-out and rank. Every passing ordinary test at a specified
  rank and sort occurs in these finite tables.
- Reduced tests use sparse variable rows or single-letter rows.
  The data length bounds the actual rank and all individual
  candidate words. Every passing reduced test at a specified
  rank and sort is enumerated given the corresponding bounded
  regular word inventory.
- Native rule shape equality is executable, including dependent
  child arities and the template proof fields.

Next: assemble the finite tests across rank and sorts into a
single native counted grammar with starts and raw-data constants.
The sparse conversion of target grammars, annotated witness
counts, and end-to-end time bound are still separate. Theorem 2.3
remains partial. The manuscript, PDFs, and vendored P11 are unchanged.
