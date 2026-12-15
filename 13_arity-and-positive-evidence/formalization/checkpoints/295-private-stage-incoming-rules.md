# 295 — Incoming rule classification for reverse parsing

At any private child stage, a rule tagged as incoming has exactly that
owning source rule, child position, and edit index. At a private head
stage it is either the core at stage zero or the unique preceding head
edit of the same owner. At an embedded old label, an incoming tag is
either a core with an empty head chain or the final head edit, and its
owner has exactly the old head label. This is a property of the actual
compiled tag-to-rule map, including possibly coincident shapes.

The three safety-of-decoding statements passed Lean warning-as-error
and their named axiom audits, with no sorryAx. Still needed: recursively
invert arbitrary compiled derivations using this classification; carry
the owning original rule through the entire decode, and verify
the counted size and thickness measures.
