# Physical mixed sequence: select and read one outgoing arc

Base: main after PR #408. Only Paper 11 formalization files are changed.

`TwoTrackCommandBlocks` registers the selector, wide arithmetic and explicit-graph reader as heterogeneous blocks of a common dispatcher. Tagged returns remain exact even after padding; both directions preserve first exits and all prefix bounds. The graph reader's exact return now records its virtual time bound as well as its tape frame.

`TwoTrackOutgoingEdge` joins three concrete commands: pick a legal vertex, copy it to an address scratch column without consuming its live value, and read the actual adjacency bit. `accepts_an_outgoing_edge` gives a bounded physical accepting witness for every genuine outgoing neighbour. This checkpoint proves that direction only; converse acceptance extraction is next. It does not implement a complete walk, identity-edge handling, surveys, or layers.

The smoke executes the literal binary controller from a deliberately displaced input head. It confirms an actual directed arc, the reversed/no-edge controls, and rejection of an out-of-range guess.

Next: prove that an arbitrary accepting physical word has an outgoing neighbour, then feed the chosen live vertex back into the indexed walk/survey loops. The implicit configuration-graph evaluator from the original input still remains open.
