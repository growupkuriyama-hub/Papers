# Checkpoint 247: blank-start preparation for the implicit graph

The current manuscript target `423ea732` and PDFs `eb465df1` are
unchanged. Work stays in Paper 13 formalization.

The new blank-start stage begins with the original input tape and
the ordinary blank work tape, not even the configuration header.
It measures the original length N, allocates 128 columns at an
explicit affine width in the physical bit length of N, then computes
the bit length of N+1 and the exact exponent k+1. It loads the fixed
program constants from its finite control, computes 2^(k+1) using the
verified physical power controller, then computes S, S² and the
initial packed configuration. The existing graph dimension and
rewind routines enter the prepared output state, with both heads
returned to the positions of the graph writer. The size proof
allows the virtual graph to be much larger than the original input;
no virtual edge or graph tape is supplied.

The main certificate is `blank_implicit_prepare_first`: actual
first exit, all-prefix workspace, exact writer bank at ordinal zero,
and protected local configuration metadata. A small width example
on the empty input instantiates that theorem (S=6, S²=36, start=2,
width 34). The accompanying executable regression runs the radices
code at N=0 and N=3 in a prepared bank, and rejects the incorrect
N-versus-N+1 bit-length calculation. The standalone build and eight
named axiom audits passed; the 211 copied snapshots are intact.

The configuration-graph **preparation** is now closed. Still open:
the real non-idle local-step test, preservation of the metadata
invariant throughout the entire DFA output loop, and standard
logspace composition / hardness. The paper-specific part was
previously verified; this checkpoint does not close the standard
external premises of Proposition 9.2.
