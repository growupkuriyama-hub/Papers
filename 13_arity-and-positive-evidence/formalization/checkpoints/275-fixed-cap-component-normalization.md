# 275 — Component semantics of singleton terminal-block normalization

Verified the word identities of all three cases of the normalization in the
fixed-cap learning corollary (Stage 9, learning.tex): keep the first letter
of each run before a slot and prefix the tail to its payload; keep the last
letter of the trailing run and send its prefix to the final slot's suffix
buffer; handle a variable-free component by restoring its tail above its
defining rule. The component semantics support both buffers on the same
slot. An existing separating run remains nonempty, there is no adjacent
literal pair in the rewritten skeleton, and the slot count is unchanged.

Warning-as-error, three finite regressions, and four named axiom audits
passed with no sorryAx. This is a component-level equality, not yet a
grammar derivation equivalence or a proof of the global size/thickness
bounds. The word-level component and displayed-factor modules use separate
interfaces; grammar lifting should connect both to the actual derivations.
