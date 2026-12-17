# Bounded initializer-to-caller composition

The binary first-exit link now includes a converse at a supplied
work-space bound. No accepting branch can bypass the initializer or
cross the handoff without its complete bounded trace.

- `link_bounded_accepts_cases` decomposes physical bounded acceptance
  exactly into acceptance before the first exit, or a first exit
  followed by a bounded caller accept. Control relocation does not
  move either head. Physical intermediate phases are covered by the
  two-track compiler's all-prefix theorem.
- `with_length_accepts_iff` uses the fixed length loader before any
  finite-control caller with a nonempty nondeterministic choice
  alphabet. All initializer choices are ignored, it cannot accept on
  its own, and the caller sees the actual length register. The same
  bound applies to all prefixes of both modules on accepting branches.
- The mixed-choice regression verifies that changing the choices
  before the handoff cannot change the output, while a choice made in
  the caller can change whether it accepts.

Next: generalize the length loader to a row-stride register bank that
allocates each zero scratch column alongside the length payload on
overflow. Then implement graph access and connect the complete
counting driver with an all-prefix logarithmic bound. The general
NL = coNL machine implementation is not complete.
Manuscripts and PDFs are unchanged.
