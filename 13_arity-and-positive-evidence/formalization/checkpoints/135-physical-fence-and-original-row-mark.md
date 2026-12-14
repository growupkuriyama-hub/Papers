# Checkpoint 135: add rows across a scratch fence, mark exactly one original row

Target: stage-4 manuscript `606e14b5`. Proposition 9.2 remains partial.

- `fenced_pad_aligned` verifies appending any fixed number of rows
  and rewinding, even when an interior scratch fence is not a
  payload cell. Only cells from the old right delimiter through
  the new one change; the entire old prefix, including the fence
  and input head, is preserved. Exact first exit, debit and every
  prefix's tape bound are tracked.
- `scan_original_first` verifies the actual finite-control scan
  from the start of the original rows. It skips a row with its
  scratch bit already set, writes that one bit at the first
  unmarked row, or stops exactly at the original boundary's blank
  fence. Appended storage cannot be mistaken for an original row.
- `mark_one_rows` proves that the physical write instantiates the
  updated logical row list. The list keeps its length and
  all nonscratch columns. `mark_spends_one` decreases the number
  of unmarked rows by exactly one, and `first_untagged_none_iff`
  characterizes exhaustion. Actual tape smoke checks both a
  skipped/marked pair of rows and a separate exhaustion trace.

Next: connect the fixed blank counter prefix and this marker scan.
After 22 fixed rows, sweep to the right delimiter, back up exactly
`22*128` cells, and replace the first appended payload cell by the
blank fence. Rewind to the left delimiter. Each marked-row exit
rewinds and calls fixed eight-row `fenced_pad_aligned` before re-entry.
At the exhaustion exit, restore the fence to payload zero, rewind,
and zero the scratch column with the existing bank copy. Initial
unmarked count is `ell`, so final width must be `9*ell+22`.
The proof of this controller and the validated table header/offset
adapter are still needed before the blank-start standard-machine
claim can be made.
