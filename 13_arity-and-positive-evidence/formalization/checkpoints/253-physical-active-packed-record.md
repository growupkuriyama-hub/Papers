# Checkpoint 253: a physical active packed-source record

The public mathematical target stays at `423ea732`. This is a
component of the independent standard-workspace compiler, not
another manuscript claim.

`active_unpack_first` starts with the packed ordinal of the source
configuration and the target ordinal in physical columns. It
initializes scratch, strips the terminal offset, and uses the
three actual divisions to recover the original head positions,
work word and program control. Its wider unpack contract preserves
all other digits, including the radices used by the divisions.

`active_record_compare_first` then physically reads the recovered
control, the actual original-input symbol at the recovered input
head and the actual old work bit. It dispatches to the finite
candidate scan, comparing every candidate tried with the same
protected target and short-circuiting on the first match. The
returned flag is exactly `packedArcBit` for an active source.
There is no unpacked source, selected action, input-symbol, or
edge oracle in its entry conditions.

Physical smoke inputs start the unpacked source rows with junk:
a packed active vertex reaches the accepting target when the
observed input is a bit, not when its source head is on the
left marker. An incorrect expected answer fails. The root
build, three named axiom checks and 211 snapshot hashes passed.
Neither TeX file, PDF, nor Paper 11 was changed.

Remaining connection: strengthen the active reader's return
frame from protected source/target metadata to all permanent
writer registers; combine it with the verified terminal, clock
and final queries; preserve the header invariants through the
complete DFA writer. The standard proof then uses a single
nonacceptance compiler plus two forms of virtual-input composition
as in checkpoint 248. No unconditional Proposition 9.2
closure is claimed.
