# Checkpoint 131: the fixed binary verifier on a prepared tape

Current target: manuscript `0649b246`, Proposition 9.2 (partial).

The loop now calls the exact physical counting round as many times as the
initial depth fuel specifies. Five checked register transfers advance the
depth and rearm the round; the final survey tests the sink against the last
certified layer. The soundness direction considers arbitrary choices and
first exits, not just the prescribed accepting choices.

- `physical_counting_layer` proves exact nonmembership in the layer at
  depth equal to the sum of the initial depth and fuel.
- `compiled_prepared_automaton_test` starts at depth zero with fuel one
  less than the number of ordinal vertices. Short reachability witnesses
  make the final test equivalent to the paper's table condition.
- `DiagnosticColumns.layerGeometry` proves all nonaliasing and buffer
  obligations for one 128-column layout. The only variable preconditions
  are numeric capacities and legal table dimensions.
- `DiagnosticColumns.fixed_prepared_test` uses that **same fixed machine**
  at every input size. It assumes an aligned tape containing the explicit
  integers in `DiagnosticColumns.initialColumn`. The first old cardinality,
  one, is proved from the depth-zero layer. The fixed compiler preserves
  the tape bound at every prefix of the accepted computation.

Verification: full standalone build, axiom audit, concrete dispatcher
and column-value regressions, and immutable-source snapshot hashes.
Next: obtain the bounded input representation and actual bank contents
from a blank start. The original input bits are not duplicated by the
prepared verifier. A uniform all-branches cutoff, or a direct metering
proof for accepting witnesses, is still needed for the time claim.
