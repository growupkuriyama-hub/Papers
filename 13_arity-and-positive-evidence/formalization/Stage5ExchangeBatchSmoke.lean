import P13.Stage5ExchangeAverage
import P13.Stage5OrderedBatch

open Finset P13.OneHole P13.OneHole.Stage5

-- Take two unequal gaps to ensure the literal factors are in order.
example : collectedBatch (FreeMonoid.ofList [(0 : Nat)]) (FreeMonoid.ofList [1]) 1 [1,2]
    = FreeMonoid.ofList [0,1,1,0,1] := by
  apply FreeMonoid.toList.injective
  decide

example : ∃ a c : Fin 3, a<c ∧ 3-2≤3*(3 : ℕ).choose 3*
    (middle (fun _ _ _ : Fin 3 => True) a c).card := by
  apply endpoint_average (by decide) (by decide)
  intro F hF
  have hU : F=univ := eq_univ_of_card F (by simpa using hF)
  subst F
  exact ⟨0,mem_univ _,1,mem_univ _,2,mem_univ _,by decide,by decide,trivial⟩

#check @ordered_batch_change
