# Executable word-span membership chart

* `RuleTable.acceptsWord` is an executable Boolean test for the
  four-form CFG tables used by the word model: empty, letter, unit,
  and binary rules. It has no membership oracle.
* `acceptsWord_spec` proves exact agreement with the grammar's
  derivation semantics. The chart includes empty spans and both
  endpoint splits; cyclic unit rules cannot inject an ungrounded item.
* Every chart cell is a label and two bounded indices. The chart
  fuel is the cardinality of that universe. The clauses are enumerated
  from the raw table and at most three indices each; explicit bounds
  on the number of cells and clauses are kernel-checked.
* The focused smoke file includes a unit cycle with and without a
  ground rule, nullable children on either side of a fork, rejection
  of an absent letter, and identical empty premises in one fork.

Full build, 41 warning-as-error smoke files and full axiom audit
without sorryAx. See [the log](word-span-chart-2026-12-12.log).

**Next:** construct the finite table from the word reconstruction and
prove equivalence to its quotient grammar. Separately account for the
cost of operations in a learner update, rather than equating the
number of chart facts with running time.
