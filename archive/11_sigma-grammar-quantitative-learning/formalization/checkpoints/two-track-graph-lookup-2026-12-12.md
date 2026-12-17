# Reusable graph edge lookup from arbitrary input position

The physical input head can be recovered after a preceding query
by rewinding and skipping the three header fields. This positioning
routine uses only finite control and never changes the work tape
or work head. Query indices are taken from live caller registers,
not from the originally encoded source and target.

- `origin_first_exit` and `compiled_graph_origin`: exact reset to
  the first adjacency cell, from any input position, with the
  entire work tape unchanged.
- `compiled_graph_lookup`: position, compute the relative
  row-major offset, and read the actual adjacency bit. Only the
  temporary counter and accumulator columns are consumed; all
  other live columns and cells outside the bank survive. The
  all-prefix physical space bound covers the complete call.
- Binary regressions vary queried vertices independently of the
  encoded vertices and start at the left boundary, within the
  matrix, or at the right boundary.

## Remaining standard-machine work

A counting run can now be given a physical edge-query macro on the
literal graph word. It still needs a finite controller which
chooses vertex indices, checks their range, populates and preserves
the live/temp columns, and invokes this query repeatedly with its
result. Then prove the arbitrary-branch soundness, completeness and
uniform logarithmic workspace of that counting machine, and link its
input format to the encoded configuration graph used by the
reduction. This checkpoint is not the whole verifier.
Manuscript and PDFs are unchanged.
