import P13.Stage5ConsecutiveBatch

open P13.OneHole.Stage5

private def unitWord : FreeMonoid Bool := FreeMonoid.ofList [false]
private def editWord : FreeMonoid Bool := FreeMonoid.ofList [true]

-- Positive minimum distance, a nonuniform second piece, and a literal order.
example : (consecutiveBatch unitWord editWord 2 3 [2,4]).toList =
    [false,false,false,true,true,false,false] := by native_decide

example : (consecutiveBatch unitWord editWord 2 3 [2,4]).length+2=9 ∧ 0<2 := by
  have hMin : ∀ d∈[2,4], 2≤d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro d hd
    rcases hd with hd|hd <;> subst d <;> decide
  have h := consecutive_batch_exact_debit (W:=FreeMonoid Bool)
    FreeMonoid.length (by simp) (fun x y => FreeMonoid.length_mul x y)
    unitWord editWord 2 3 [2,4] hMin (by decide) (by decide)
  exact h

-- The empty suffix keeps the complete initial piece unchanged.
example : consecutiveBatch unitWord editWord 2 3 [] = unitWord^3 := rfl
