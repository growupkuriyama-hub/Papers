# Lean checkpoint: clock-layered reduction for general reachability

- An arbitrary finite read-only indexed transition graph can be
  reduced to an explicitly ordinal-numbered DAG. A step advances
  the clock and either takes an actual graph edge or takes an idle
  step. Every output edge strictly increases its actual ordinal.
- The output path can be projected to a genuine input path; conversely
  a short input path can be padded to the last layer. The shortest-path
  witness bound thus gives an exact iff on finite graphs.
- The output is a streamed Boolean adjacency matrix with a local ordinal
  letter scan. A fixed register layout has the checked bit envelope
  15*b+3 when n+m+B+2 <= 2^b. These are logarithmic-space arithmetic/read
  registers, not runtime or allocation claims for Lean's evaluator.
- This generalizes the previous paper-local NL interface. Next is the
  concrete bounded-work-tape machine encoding; no general class theorem
  is used as a new axiom. Manuscript, PDFs, and other papers untouched.
