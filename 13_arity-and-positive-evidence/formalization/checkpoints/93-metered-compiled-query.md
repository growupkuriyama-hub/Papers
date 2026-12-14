# Checkpoint 93: whole compiled roster and query with paid labels

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- Enumerate rank, sort and template cases; emit each passing tuple-name
  production using its exact membership proof. Add original positive
  data as literal start rules and execute the actual normalized
  start-link checks. The resulting list matches the old finite table.
- Tagged-rule deduplication now compares words in the labels, variable
  coordinates, and literal characters. The grammar is formed directly
  from the resulting duplicate-free list. There is no second uncharged
  construction of the old compiler's finite table.
- The parser takes the actual roster and pays the cost of comparing
  word-bearing labels, even inside chart saturation. An explicit
  polynomial label cap supplies the fuel, without constructing a label
  universe merely to read its cardinality. The independent empty-word
  bit is checked against the original data.
- `compileQuery_correct` is exact for any proved row source. The
  companion `compileQuery_steps` includes all subsequent work, given
  bounds on the source's measured roster generation and on reduction.
  Both bounds are retained as explicit parameters: this checkpoint
  does not claim the fixed-cap runtime from raw input yet.

Next: derive those parameters from the actual observed substring and
bounded regular word inventories, and compose the inclusion decision.
No changes to manuscript, PDFs, or vendor sources.
