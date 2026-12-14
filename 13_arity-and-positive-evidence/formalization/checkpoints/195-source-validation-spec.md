# Checkpoint 195: exact source-format validation

The canonical source of the physical DFA reduction has four unary fields,
a dense prefix of transition cells, and one final bit per state.
`parse_source_iff` proves the literal four-separator parser exactly inverts
its encoding, with no assumption on the raw input.

`source_validator_exact_language` proves that the executable functional
validator accepts precisely the canonical encodings of DFAs with a
nonempty alphabet. It checks the canonical width, start-state range,
complete payload length, and strict range of every transition cell.
From an arbitrary accepted encoding it reconstructs the source function
and final flags and proves byte-for-byte re-encoding; no representability
promise or unconstrained padding is used.

This spec is not yet an implementation on a standard physical binary
machine or a totalized reduction. The existing physical source writer
continues to be certified only on canonical inputs. The checked parser,
numeric header checks and table-walk scheduling of the target recognizer
are candidates for reuse with the extra flag suffix and start field.

Tests: accept a final one-state source with zero start index; reject a
bad start, wrong width, too short payload, out-of-range cell, and missing
separator. No changes to the manuscript/PDF or the Paper 11 snapshots.
