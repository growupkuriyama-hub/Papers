# Checkpoint 244: a physical register power call

The independent standard-machine part of Proposition 9.2 needs the
radix 2^(k+1) for packed work tapes before writing a configuration
graph. `RegisterPowerTwo.lean` reuses the existing embedded mask
controller, rather than specifying a second power oracle. The exponent
is an actual binary register; it is scratch. The same finite control
works for every fitting exponent. The exact result, the unchanged zero
and all other columns, both returned heads, unchanged markers,
and the all-prefix bound are certified by `power_two_first`.
The debit is (2e+1)(4CW+3) for e, column count C and width W.

`RegisterPowerTwoSmoke.lean` executed the physical controller at
exponents 0, 1 and 3, checked protected digits and the heads, and
confirmed that an incorrect expected output fails. The warning-as-error
source check and named axiom audit passed; all 211 snapshot hashes matched.
The baseline manuscript and previous regression inventory are unchanged.

Next: use the numeric power in blank-start graph header arithmetic;
the physical graph ordinal and branch reader, non-idle real edge
check, and standard complexity closure are separate obligations.
No manuscript or PDF changes.
