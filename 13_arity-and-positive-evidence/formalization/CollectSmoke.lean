import P13.UniformReduction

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

example (w : Word Bool) : BoundedShape 5 97 (Collect.normalize blind w) := by
  change BoundedShape (blockLength Bool Unit)
    (3*Fintype.card Bool^blockLength Bool Unit+1) (Collect.normalize blind w)
  exact Collect.normalize_shape blind w

example (w : Word Bool) : Collect.OnePowerShape 5 32 (Collect.normalize blind w) := by
  change Collect.OnePowerShape (blockLength Bool Unit)
    (Fintype.card Bool^blockLength Bool Unit) (Collect.normalize blind w)
  exact Collect.normalize_one_power blind w

example : (Collect.normalizeMetered blind 100 (key*key)).1.toList =
    [false,true,false,true,false,true,false,false,true,false] := by decide

example : (Collect.normalizeMetered blind 100 (key*key)).2 ≤
    10*(10 + Collect.stepConstant 5 32 100)+7*10+12*32+2 := by decide
