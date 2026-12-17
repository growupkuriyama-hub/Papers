import P11.LayeredReachability

namespace P11.Complexity.Layered.Smoke

open Relation P11.FixedTyping.LabelledGraph

private def cycle (p : Fin 3) (_ : Fin 1) : Fin 3 :=
  if p=0 then 1 else if p=1 then 0 else 2

-- The original graph has a cycle, but the emitted graph is strictly
-- ordered. Padding a one-step witness does not invent a third endpoint.
example : ReflTransGen (fun i j : Fin 9 => edgeBit cycle 2 i j=true) 0 7 :=
  (encoded_iff cycle 0 1).mpr ⟨[0],rfl⟩

example : ¬ ReflTransGen (fun i j : Fin 9 => edgeBit cycle 2 i j=true) 0 8 := by
  intro h
  obtain ⟨w,hw⟩ := (encoded_iff cycle 0 2).mp h
  have inv (p : Fin 3) (hp : p.val < 2) (w : List (Fin 1)) :
      (read cycle p w).val < 2 := by
    induction w generalizing p with
    | nil => exact hp
    | cons a w ih =>
      apply ih
      have h : p=0 ∨ p=1 := by
        rcases p with ⟨q,hq⟩
        have hp' : q<2 := hp
        have hh : q=0 ∨ q=1 := by omega
        rcases hh with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases h with rfl | rfl <;> simp [cycle]
  have hf := inv 0 (by decide) w
  rw [hw] at hf
  exact (by decide : ¬ (2 : Fin 3).val < 2) hf

example : edgeBit cycle 2 0 4 = true := by native_decide
example : edgeBit cycle 2 4 0 = false := by native_decide

end P11.Complexity.Layered.Smoke
