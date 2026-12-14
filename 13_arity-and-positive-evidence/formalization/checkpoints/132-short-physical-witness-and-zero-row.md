# Checkpoint 132: bounded accepting witnesses and the first initialization primitive

Target `0649b246`, Proposition 9.2 remains partial. The accepted witness
for the fixed prepared machine can now be chosen with a proved polynomial
number of **binary transitions**.

- `shorten_within_accept` replays a bounded accepting computation in the
  finite restricted configuration graph. It removes cycles there, then
  lifts the shorter path back to a bounded computation on the actual
  binary tape. The argument holds for any supplied prepared start and
  applies even when the original witness repeats configurations.
- `short_fixed_prepared_test` combines the precise equivalence with
  the bound `C * (N+1)^2306`, where `C` depends only on the fixed code,
  `N` is the number of input bits, and the binary tape cap plus one is
  `2304 * Length.width N + 5890`. This intentionally coarse degree
  does not replace the manuscript's separate linear-time graph algorithm
  in its table-operation model. It bounds a shortest accepting witness,
  not every rejecting branch or the cost of finding the witness.
- `append_zero_counter_row` performs `C+1` actual two-track steps for a
  row of `C` columns. It overwrites the old right delimiter with a high
  zero row, sets the new delimiter, and returns there with the input head
  and all existing counter values unchanged. Its bound checks every
  prefix. A physical replay checks the old bits, new row, separator and
  untouched cells.

Next: implement the repeated row extension and rewind from
`blank_length_entry_first`, using a scratch marker distinct from both
delimiters, so the width grows to `9*ell+22` where `ell` is the raw
payload length width. Then implement a uniform validated dimension
encoding and initial values. The actual raw table reader must still
see precisely the table payload, not its dimension metadata; verify
the input adapter instead of assuming the extra bits are invisible.
Connect the resulting deterministic initialization to the fixed
verifier and prove exact acceptance at the blank start in the
standard bounded binary model. Do not report Proposition 9.2 complete
before the blank-start bridge is proved.
