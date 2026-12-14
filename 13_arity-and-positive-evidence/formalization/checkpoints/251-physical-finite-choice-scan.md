# Checkpoint 251: an actual deterministic finite choice scan

Given an already decoded live source and its finite control,
input symbol and old bit, `active_choice_compare_first` now
implements the full local existential choice check on the
physical work tape. Every candidate reconstitutes the private
scratch fields from the same saved source, reads the same
protected target ordinal, executes exactly one chosen instruction
as in checkpoint 250, and returns the exact bit. A true result
skips every later candidate. With no available choices, the
output is false. This is a deterministic scan, not a
nondeterministic guess or an assumption about the local edge.

`FiniteRoutineSwitch` independently verifies entry from a finite
control tag into one of several different controller sizes. The
tag is a finite program state, not a numerical input oracle, and
only the selected physical rules are run.

Both direct smoke files were checked with warnings as errors.
The optional longer regression `tests/ActiveChoicesTwoLiveInstructions.lean`
ran two competing actual next instructions, including a case
where the second must recover the original source after a
failed first comparison. The previous small working-tape
snapshot check and the five new named axiom checks passed.
No change to either manuscript, PDF, or Paper 11.

Next: obtain the three source tags from actual observation
and active-ordinal decoding, and package the whole non-idle
reader in the implicit graph writer with preserved metadata.
The standard-complexity proof still awaits that compiler and
the virtual-input composition/preimage closure.
