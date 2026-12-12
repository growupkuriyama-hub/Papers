import P13.SelectedMove

open P13 P13.Search P11.FixedTyping

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

private def typing : PosWord (Fin 4) →ₙ* Unit where
  toFun _ := ()
  map_mul' _ _ := rfl

-- The manuscript block length is 3+4·1²; the first repeated internal
-- letter in this block is 1. The actual selector must find those positions.
private def block : List (Fin 4) := [0,1,2,1,0,2,3]

example : (selectCut typing block).isSome = true := by native_decide

example : (selectCut typing [0,1,2,3,0]).isNone = true := by native_decide

example :
    (selectedMove typing (FreeMonoid.ofList (block ++ block ++ block))).map
      FreeMonoid.toList = some ([0,1,0,2,3,0,1,2,1,2,1,0,2,3] ++ block) := by
  native_decide

example :
    (selectedMove typing (FreeMonoid.ofList (block ++ block))).isNone = true := by
  native_decide
