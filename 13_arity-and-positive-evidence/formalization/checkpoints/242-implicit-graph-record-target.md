# Checkpoint 242: exact record target for the implicit configuration-graph reader

The checked manuscript source is `423ea732`, followed by PDF refresh
`c1190168`. The last change since checkpoint 241 only displays
the introductory example differently, and the bilingual numbered
mathematical roster still matches all 52 coverage entries.

`dag_transition_single_observation` states the exact Boolean graph
record in the interface of checkpoint 241. Divide the two vertex
indices by the bounded configuration count to obtain clock layers,
and use remainders for configuration ordinals. Require exactly one
time step; allow either an unchanged configuration (the clock idle
edge) or an ordinary machine edge. The latter reads one source
symbol at the packed starting configuration's input head, then
tests the possible fixed choices via `localArc`. No adjacency
matrix appears in this computation. `dag_final_direct_test` is a
single numeric equality with `size * clock`, the accepting rank at
the last layer, not acceptance at some earlier layer.

`raw_standard_dfa_emptiness` establishes the exact semantic polarity
in the literal `RawEmptyDfa` codec for the original program under
its accepting-space bound. The uniqueness of successful output of
the existing total DFA writer ensures this applies to the
existential-encoding definition, not just a chosen parse.

The bank width is also explicit. If one packed configuration needs
at most `bits` bits, the number of clocked vertices is its count
squared. `implicit_graph_header_fit` bounds the largest payload
counter and the physical output-word width by the register budget
`6*bits+4`. `implicit_graph_logarithmic_bank` also fits the actual
raw input address with an affine logarithmic choice of `bits`.
It does not erroneously use the input length as an upper bound on
the number of virtual graph vertices.

This is a checked specification for the reader of checkpoint 241,
not its physical implementation. Next: initialize configuration
count and clock integers from the actual input-length bank; run
two protected physical div/mod operations and the +1 guard; reuse
the packed source choice evaluator while preserving the caller bank
and rewinding the physical input; finally link the virtual reader
to the prepared writer. The complement and generic logspace
composition needed for independent standard completeness remain
separate.

The focused build, seven concrete bit/boundary cases, eight named
axiom checks (no `sorryAx`) and 211 snapshot hashes passed.
