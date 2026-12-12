# A fixed controller reads and writes one bit itself

The command clears its old mask, generates 2^j by bounded physical
doubling, copies the target word, reads the actual old bit from that
copy, then uses the correct add/subtract/unchanged branch. It neither
trusts a caller's old bit nor needs a supplied mask. The computed word
equals the mathematical packed tape update, exactly. All scratch
writes are confined to the declared five columns, the input head is
preserved, and the fixed-binary physical replay stays within the same
space envelope. The first-return converse excludes any competing exit.

The addressed version derives W-1-j from a preserved width-minus-one
register and the single caller-supplied j. Its scratch input is deliberately
wrong in the regression: the command must compute rather than assume it.
The first-return and physical space contracts also cover this prelude.
The bank and its width register still need to be prepared.
The standalone branch tests and the whole-command tests include setting,
clearing and unchanged values, and a false expected-output control.

Next: read the original
input symbol for a numbered configuration, and combine the local
packed transition with a full fixed-control implicit edge oracle.
No claim is made here that the external NL=coNL theorem has a
finished blank-tape simulator or oracle composition.

Validation: full P11 build, 144 warning-as-error smoke files, and full axiom audit with no `sorryAx`.
