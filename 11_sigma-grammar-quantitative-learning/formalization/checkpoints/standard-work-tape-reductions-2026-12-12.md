# Lean checkpoint: bounded-work-tape configurations and counting

- Fixed finite nondeterministic control, a read-only binary input
  with two end markers, and one bounded binary work tape with a
  head. Accept/reject are absorbing. The transition table of the
  program is independent of input length.
- Exact ordinal computation graph with explicit mixed-radix encoders.
  The tape codec agrees pointwise with integer bit inspection.
  A single masked XOR implements a work-bit write without changing
  any other cell; the packed configuration-step agrees with the
  original step. Ordinary halting and invalid-head cases are distinct.
- Clock-layering puts arbitrary finite machine computations into
  topologically numbered Boolean DAGs without changing acceptance.
  Compressing and composing the paper's emitter gives an output
  transition table satisfying (F) exactly when the machine does
  not accept. Output cells can be regenerated without retaining
  the intermediate graph or edge list.
- Explicit register envelopes: the configuration count fits in
  h+b+2*(c*b+a)+2 bits when input length is enveloped by 2^b and the
  number of work cells is at most c*b+a. In an envelope 2^B for
  configurations and choices, the packed-machine DAG emitter and
  composite table emitter have checked scratch bounds 18*B+40 and
  70*B+95. These count bounded indexed words, including the work
  bits, not allocation by Lean's evaluator.
- The earlier inductive-counting verifier now applies directly to
  a general packed-machine configuration graph. It recognizes
  nonacceptance, with checked reference scratch envelope 12*B+20.
  This is not yet a verified compiler from the counting register
  procedure back into a single fixed work-tape instruction table.
- Regression covers nondeterministic branch choice, reading input,
  writing a work bit, the encoded failure boundary, and neighboring
  work-bit preservation. Manuscript, PDFs, and other papers untouched.
