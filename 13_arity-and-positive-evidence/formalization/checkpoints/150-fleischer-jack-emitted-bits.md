# Checkpoint 150: local reduction outputs and the bounded-machine interface

Source target `777d73eb`. Proposition 9.2 is still partial at the
uniform standard-tape level.

- The Fleischer–Jack output address specifies a dead, reset or advance
  cell before source data is queried. A nonconstant cell reads a
  single final-state flag and at most one transition cell. The emitted
  row-major entry and bit agree with the exact canonical payload.
  Indexed scratch registers have a 13b+3 bit bound when n+m+2≤2^b;
  the encoded output length is at most 6(n+m+2)^6.
- Adding one nonfinal start and one neutral letter preserves source
  nonemptiness even if the original start was final. This removes the
  source promise in the finite reduction and its blank-start test.
- `bounded_canonical_table_test` and
  `delayed_fleischer_jack_bounded_test` bridge the verified physical
  runs to the finite-work-tape `Accepts` predicate with its exact cap.

A cardinality bound and local read plan do not implement a physical
output transducer. Next implement the output cursor and source-record
queries, and finish the uniform length/cell-validation gate and
standard-machine space enforcement. Report the scope of each result.
