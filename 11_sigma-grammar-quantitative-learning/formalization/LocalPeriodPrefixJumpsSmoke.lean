import P11.LocalPeriodTransientRepresentative
import Mathlib.Data.ZMod.Basic

open P11.FixedTyping.LocalPeriod FreeMonoid

-- The last zero-return boundary is 2, not the trivial initial one.
local instance : Fintype (Multiplicative (ZMod 2)) := inferInstanceAs (Fintype (ZMod 2))
private def typing : FreeMonoid Bool →* Multiplicative (ZMod 2) :=
  FreeMonoid.lift (fun b => Multiplicative.ofAdd (if b then 1 else 0))

example : prefixValue typing 1 [true,true,true] 2=1 := by decide
example : prefixValue typing 1 [true,true,true] 3≠1 := by decide

example : ∃ fs : List (Jump typing),
    (fs.map Jump.literal).flatten=[true,true,true] ∧
    (fs.map Jump.state).Nodup ∧ fs.length≤2 := by
  obtain ⟨fs,hs,hn,_⟩ := exists_jump_partition typing 1 [true,true,true]
  have h := @Finset.card_le_univ (Multiplicative (ZMod 2)) _ (fs.map Jump.state).toFinset
  rw [List.toFinset_card_of_nodup hn,List.length_map] at h
  exact ⟨fs,hs,hn,h.trans (by decide)⟩
