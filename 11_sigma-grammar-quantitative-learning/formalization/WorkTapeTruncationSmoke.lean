import P11.WorkTapeStandardConnection

namespace P11.Complexity.WorkTape.TruncationSmoke

open P11.FixedTyping.LabelledGraph

-- Visit cell 1, come back to cell 0, then accept. Bounding only
-- the final head position would miss the intermediate excursion.
private def excursion : Program 3 1 where
  initial := 0
  action p _ _ _ :=
    if p=0 then .next 1 true .stay .right
    else if p=1 then .next 2 false .stay .left
    else .accept

private def emptyInput : Fin 0 → Bool := fun i => i.elim0

example : Reach (unboundedStep excursion emptyInput) (unboundedStart excursion) none :=
  ⟨[0,0,0],rfl⟩

example : Accepts excursion emptyInput 1 := ⟨[0,0,0],rfl⟩

example : ¬ Accepts excursion emptyInput 0 := by
  rintro ⟨w,hw⟩
  have sink (u : List (Fin 1)) : read (step (k:=0) excursion emptyInput) reject u=reject := by
    induction u with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases w with
  | nil => contradiction
  | cons a u =>
    change read (step (k:=0) excursion emptyInput) reject u=accept at hw
    rw [sink] at hw
    contradiction

example : ∃ k, Accepts excursion emptyInput k :=
  (unbounded_iff_exists_limit excursion emptyInput).mp ⟨[0,0,0],rfl⟩

end P11.Complexity.WorkTape.TruncationSmoke
