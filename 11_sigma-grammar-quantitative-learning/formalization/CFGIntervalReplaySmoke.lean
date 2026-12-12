import P11.CFGIntervalReplay

open P11.FixedTyping.BinaryCFG
open P11.FixedTyping.BinaryCFG.CutFrontier

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def p2 : Parse g () :=
  .fork (Y := ()) (Z := ()) trivial (.leaf (a := 1) trivial) (.leaf (a := 2) trivial)

private def p4 : Parse g () := .fork trivial p2 p2
private def p8 : Parse g () := .fork trivial p4 p4

private def short : ShortChoice g 1 :=
  fun _ => ⟨.leaf (a := 9) trivial, Nat.le_refl 1⟩

example : ((locations short {1,7} p8 0).map Prod.fst) = [0,1,2,4,6,7] := by decide

example : (replay short {1,7} (fun i => decide (1 ≤ i ∧ i < 7)) p8 0).yield = [1,9,9,9,9,2] := by
  decide

example : (replay short {1,7} (fun i => decide (i < 1 ∨ 7 ≤ i)) p8 0).yield = [9,2,1,2,1,2,1,9] := by
  decide

example :
    ((locations short {1,2,6,7} p8 0).filter (within 2 6)).map Prod.fst = [2,4] := by
  decide

example : (locations short {1,2,6,7} p8 0).filter (within 2 6) =
    (locations short {2,6} p8 0).filter (within 2 6) :=
  filter_between short {1,2,6,7} (by decide) (by decide) (by decide) (by simp) p8 0
