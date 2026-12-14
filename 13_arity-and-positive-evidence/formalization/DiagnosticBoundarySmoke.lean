import P13.UnbranchedPathCover
import P13.RestrictedTestDecision
import P13.ObservationIdempotents
import P13.NativeGrammarCharge

#check P13.Diagnostics.transient_iff_path
#check P13.Diagnostics.transient_bounded_regular
#check P13.Observation.idempotents_all
#check P13.Diagnostics.multiplication_table_test
#check P13.Diagnostics.table_failure_short
#check P13.Diagnostics.recognizing_morphism_invariant
#check P13.Diagnostics.restrictedDecision_correct
#check P13.MCFG.TupleLearning.NativeLearner.compiled_size

namespace RestrictedColumnRegression

local instance : Semigroup Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc

private def name : Fin 3→Bool := fun a => decide (a.val<2)
private def alphabet : List (Fin 3) := [0,1,2]

-- The two unmarked letters do not commute. Forbidding the marker
-- exposes their type; requiring the marker does not expose it.
#guard P13.Diagnostics.restrictedDecision name [false,true] alphabet [fun b => b] == false
#guard P13.Diagnostics.restrictedDecision name [false,true] alphabet [fun b => !b] == true

end RestrictedColumnRegression
