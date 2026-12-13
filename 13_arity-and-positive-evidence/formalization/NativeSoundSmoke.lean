import P13.NativeRuleReplay
import P13.NativeReducedInventory

open P13 P13.MCFG.TupleLearning.NativeLearner P11.FixedTyping

namespace NativeSoundSmoke

local instance : Semigroup PUnit where
  mul _ _ := PUnit.unit
  mul_assoc _ _ _ := rfl

def observer : PosWord Bool →ₙ* PUnit := ⟨fun _ => PUnit.unit,fun _ _ => rfl⟩

-- An empty sample cannot sanction any positive hypothesis word.
example : ordinaryAccepts (show 0<1 by decide) observer ∅ 2 (FreeMonoid.of true)=false := by
  cases h : ordinaryAccepts (show 0<1 by decide) observer ∅ 2 (FreeMonoid.of true)
  · rfl
  · have hSub : TupleContext.SubUpTo observer (∅ : Set (Word Bool)) 1 := by
      intro d _ _ x y _ hS
      obtain ⟨E,hE,_⟩ := hS
      exact hE.elim
    exact (ordinary_comparison_sound _ _ _ _ hSub le_rfl (by simp) h).elim

#check @native_sound
#check @ordinary_comparison_sound
#check @reduced_comparison_sound
#check @inventory_exact
#check @uncapped_reduced_sound
#check @replay_test
#check @replay_start

end NativeSoundSmoke
