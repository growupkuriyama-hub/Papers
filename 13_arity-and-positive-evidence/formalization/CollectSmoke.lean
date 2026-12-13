import P13.CollectScan

open P13 P11.FixedTyping

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

private def blind : PosWord Bool →ₙ* Unit where
  toFun _ := ()
  map_mul' _ _ := rfl

private def key : Word Bool := FreeMonoid.ofList [false,true,false,true,false]

example : (Collect.normalize blind (key*key)).toList =
    [false,true,false,true,false,true,false,false,true,false] := by decide

example : (Collect.normalize blind 1).toList = [] := by decide

example (w : Word Bool) : (Collect.normalize blind w).length = w.length :=
  (Collect.normalize_sound blind w).length_eq.symm
