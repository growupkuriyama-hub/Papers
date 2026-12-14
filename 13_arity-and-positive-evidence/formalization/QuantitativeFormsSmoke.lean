import P13.QuantitativeForms

open P13 P11.FixedTyping

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

private def blind : PosWord Bool →ₙ* Unit where
  toFun _ := ()
  map_mul' _ _ := rfl

private def key : Word Bool := FreeMonoid.ofList [false,true,false,true,false]

example : (Observation.representativeMetered blind blind 1 100 key).1.toList =
    [false,true,false,true,false] := by decide

example : (Observation.representativeMetered blind blind 1 100 key).2 = 6 := by decide

example (w : Word Bool) : (Observation.representativeMetered blind blind 2 100 w).1.length =
    w.length := by
  change (Collect.normalizeMetered (joint blind blind) 100 w).1.length = w.length
  rw [Collect.normalizeMetered_fst]
  exact (Collect.normalize_sound (joint blind blind) w).length_eq.symm
