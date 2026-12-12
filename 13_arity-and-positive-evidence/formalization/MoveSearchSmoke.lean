import P13

open P13 P13.Search P11.FixedTyping

private def standardCut : LoopCut (Fin 4) where
  pre := ⟨FreeMonoid.ofList [0], by intro h; exact List.cons_ne_nil _ _ (FreeMonoid.ofList.injective h)⟩
  anchor := ⟨FreeMonoid.ofList [1], by intro h; exact List.cons_ne_nil _ _ (FreeMonoid.ofList.injective h)⟩
  middle := FreeMonoid.ofList [2]
  post := ⟨FreeMonoid.ofList [3], by intro h; exact List.cons_ne_nil _ _ (FreeMonoid.ofList.injective h)⟩

private def block : List (Fin 4) := [0, 1, 2, 1, 3]
private def select (xs : List (Fin 4)) := if xs = block then some standardCut else none

example :
    (firstMove 5 select (block ++ block ++ block)).map FreeMonoid.toList =
      some ([0, 1, 2, 1, 2, 1, 3, 0, 1, 3] ++ block) := by native_decide

-- No spare occurrence: the move is not licensed.
example : (firstMove 5 select (block ++ block)).isNone = true := by native_decide

-- A selector returning a cut for a different block is rejected.
example :
    (firstMove 5 (fun _ => some standardCut) (List.replicate 15 0)).isNone = true := by
  native_decide
