import P11.LocalPeriodSamePhase

open P11.FixedTyping.BinaryCFG

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def slot (a b : Nat) : Swap g () :=
  ⟨.leaf (a := a) trivial,.leaf (a := b) trivial⟩

private def plan : Plan g () :=
  .both (Y := ()) trivial (.left trivial (.seed (slot 1 10)) (slot 2 20)) (.seed (slot 3 30))

example : (plan.replayMixed (fun i => decide (i=1)) (fun i => decide (i=0)) 0).yield = [10,20,3] :=
  by decide

example : (plan.replayMixed (fun _ => false) (fun i => decide (i=1)) 0).yield = [1,2,30] :=
  by decide

example : (plan.replayMixed (fun _ => false) (fun _ => false) 0).yield = [1,2,3] :=
  by decide

open P11.FixedTyping.LocalPeriod

example : slice (powerWord [1,2,3] 4) 1 4 = slice (powerWord [1,2,3] 4) 4 4 :=
  slice_same_phase _ (by decide) (by decide) (by decide)

example : slice (powerWord [1,2,3] 4) 4 4 ≠ slice (powerWord [1,2,3] 4) 5 4 := by decide
