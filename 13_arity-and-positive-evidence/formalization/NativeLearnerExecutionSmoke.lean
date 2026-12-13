import P13.NativeLearnerExecution

open P13 P13.MCFG P13.MCFG.TupleLearning P11.FixedTyping
open P13.MCFG.TupleLearning.NativeLearner P13.MCFG.TupleLearning.Candidates

namespace NativeLearnerExecutionSmoke

local instance : DecidableEq (Word Bool) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

local instance : Semigroup PUnit where
  mul _ _ := PUnit.unit
  mul_assoc _ _ _ := rfl

def observer : PosWord Bool →ₙ* PUnit :=
  ⟨fun _ => PUnit.unit,fun _ _ => rfl⟩

def datum : Word Bool := FreeMonoid.of true
theorem datum_positive : datum≠1 := by decide

example : ordinaryAccepts (show 0<1 by decide) observer {datum} 2 datum=true := by
  apply (ordinaryAccepts_correct _ _ _ _ _).mpr
  left
  exact positive_data_covered (pool ({datum} : Finset (Word Bool))) observer id {datum}
    (show 0<1 by decide) (ordinarySource _) 2 (Finset.mem_singleton_self _) datum_positive

-- Raw positives are copied at the start even when not in the bounded name pool.
example : reducedAccepts (∅ : Finset (Word Bool)) (show 0<1 by decide) observer {datum} 2 datum=true := by
  apply (reducedAccepts_correct _ _ _ _ _ _).mpr
  left
  exact positive_data_covered ∅ observer (P13.Collect.normalize observer) {datum}
    (show 0<1 by decide) reducedSource 2 (Finset.mem_singleton_self _) datum_positive

example : ordinaryAccepts (show 0<1 by decide) observer {datum} 2 1=false := by decide

#check @catalogue_complete
#check @catalogue_sound
#check @positive_data_covered
#check @syntax_rank
#check @tested_names_equiv
#check @ordinaryAccepts_correct
#check @reducedAccepts_correct

end NativeLearnerExecutionSmoke
