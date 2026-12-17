# Native affine witnesses: finite regression checks

Claude (Anthropic) independently implemented these finite regression
checks during AI mock review. They are not a substitute for the
proofs in the manuscript, and do not constitute human peer review.

The three Python files were copied byte for byte from
[`reviews/tcs1_lens_2026-12-07/`](../../reviews/tcs1_lens_2026-12-07/)
at repository commit `09342c7ce739e20bcddf30b78ba8739be8a3d8de`.
The originals remain in place. Both drivers import the local
`tree_subst.py` checker.

To regenerate the checked-in logs, run the following from this
directory (tested with Python 3.12.16):

```sh
env -u PYTHONPATH python3 -B -Werror booklet_lower_check.py > booklet_lower_check.log
env -u PYTHONPATH python3 -B -Werror xor_reset_check.py > xor_reset_check.log
```

Both drivers exited successfully. The logs show zero detected
violations at sorts 0 and 1, both for the full finite targets and
after output-fibre restriction:

| Witness | Levels checked | Target sizes | Removed by the filter |
| --- | --- | --- | --- |
| Compact projection | 1, 2 | 2, 6 | 1, 1 |
| Dummy-position self-reset | 1 | 36 | 32 |
| XOR with a unary reset | 1 | 36 | 32 |

The all-zero sort-2 entries are not a claim about two-hole
substitutability; these runs are scoped to the monadic setting. The
drivers print result counts; check the final entry of each sort-0
and sort-1 tuple in the logs for the violation counts.
