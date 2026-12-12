# Exact reusable wider bank at every successful physical walk return

Base: main after PR #421. Only Paper 11 formalization files change.

`pending_walk_bank` preserves the eight-column even bank's allocated width, delimiters, zero, vertex count and in-range current vertex at all successful preacceptance boundaries. The work head is exactly the left delimiter. Its proof follows actual accepting control boundaries, not merely an existential indexed walk. The three arithmetic/advance sites distinguish a real handoff from forbidden in-command acceptance.

`framed_banks_at_return` combines that even-lane invariant with the exactly preserved odd lane: every bounded successful return has an ordinary complete wider bank at the same fixed location, cursor at the even left delimiter, and all auxiliary tape symbols unchanged. The proof-level smoke uses the exact head equality of arbitrary return traces.

Next: implement and verify the survey's 16-column setup and update routines (odd persistent source/depth/candidate/count/test registers, even walk registers), then the ordinal survey, checked round and layer loops. The independent NL = coNL proof is still open.
