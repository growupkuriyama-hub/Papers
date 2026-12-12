import P11.CayleyTableDecision

namespace P11.FixedTyping.Cayley.TableSmoke

local instance : Semigroup Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc

-- Two neutral aliases in the same literal fibre make the test reject.
example : (tableDecision (fun a : Fin 3 => decide (a ≠ 2))
    [false,true] [0,1,2]).value = false := by native_decide

-- Removing the alias gives the same abstract semigroup but a positive test.
example : (tableDecision (fun a : Fin 2 => decide (a = 0))
    [false,true] [0,1]).value = true := by native_decide

-- The classification is not an artefact of a chosen ordering of the tables.
example : (tableDecision (fun a : Fin 3 => decide (a ≠ 2))
    [true,false] [2,0,1]).value = false := by native_decide

private def forward (p : Fin 4) (_ : Unit) : Fin 4 :=
  ⟨min 3 (p.val+1), Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)⟩

-- A tight small path example: two rounds miss a three-edge path;
-- three rounds name it and still leave the target's zero-edge path empty.
example : (get 0 (settle forward [0,1,2,3] [()] 3 2).value).value = none := by native_decide
example : (get 0 (settle forward [0,1,2,3] [()] 3 3).value).value = some [(),(),()] :=
  by native_decide
example : (get 3 (settle forward [0,1,2,3] [()] 3 3).value).value = some [] := by native_decide

end P11.FixedTyping.Cayley.TableSmoke
