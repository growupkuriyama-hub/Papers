# Lean checkpoint: unrestricted work-tape semantics

- The machine has an unrestricted binary work tape with a natural-number
  head. Truncation simulates every step while the head is within bounds;
  an attempted escape makes the finite simulation reject. Bit updates,
  input end markers, head moves, and absorbing halts are all distinguished.
- **Exact cutoff theorem:** the finite simulator accepts iff an
  unrestricted accepting branch stays within the cap at every prefix,
  not just at the final head position. The unrestricted language is
  also the union of the bounded-tape languages; a path of length r stays
  below cell index r+1.
- **Uniform machine reduction:** for any fixed program with a supplied
  logarithmic bound on accepting computations, its language reduces to
  failure of (F). The output is emitted cell by cell from the machine's
  packed configuration DAG. The input length envelope is
  floor(log2(n+1))+1, and the emitter has an explicit affine bit bound in
  that envelope. The proof does not assume termination of rejecting
  branches.
- **Nonacceptance:** the inductive-counting verifier on the packed graph
  is sound and complete for the unrestricted machine under the same
  supplied cutoff promise. What is not yet formalized is a general
  compiler from these indexed procedures and arithmetic routines into
  a single fixed binary tape instruction table. Consequently this
  extends the standard NL argument substantially but does not claim
  a fully machine-compiled proof of the class identity NL = coNL.
- Regression: an accepting computation which visits cell 1 and returns
  to cell 0 is rejected by the one-cell simulation, and accepted with
  two cells. No manuscript, PDF or other-paper changes.
