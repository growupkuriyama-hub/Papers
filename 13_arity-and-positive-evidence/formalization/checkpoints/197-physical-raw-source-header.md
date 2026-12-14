# Checkpoint 197: blank-start physical raw source header

The actual four-field source header loader, including its blank binary
bank allocator, has a checked first exit on every raw input with four
zero separators, not only canonical DFA inputs. The return reads the
exact start, width, alphabet and state numerals, leaves the head on the
separator next to the payload, retains all other initialized columns,
and supplies a physically bounded trace. Zero and out-of-range numeric
fields are allowed in this syntactic contract.

`parse_source_some_iff_four_separators` matches the raw four-field boundary;
`blank_parsed_source_fields_first` connects it to the actual physical
program. The smoke case uses four zeros: header loading succeeds but the
pure canonical validator rejects the resulting zero dimensions. Three
zeros do not parse. This checkpoint does not yet assert physical
nonreturn on missing separators or physical numeric/payload rejection.

Next reuse the target recognizer's separator nonreturn proof, add
the canonical width, start and extended payload-size guards, and
reuse the cell sweep over just the transition part. Only then claim a
physical totalized source reduction. No manuscript changes.
