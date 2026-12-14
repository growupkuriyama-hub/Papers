import P13.IntervalMergeNormalForm

open P13.IntervalMerge P13.IntervalMerge.Native P13.MCFG

private def a : Var (fun _ : Fin 1 => 2) := ⟨0,0⟩
private def b : Var (fun _ : Fin 1 => 2) := ⟨0,1⟩

private def twoRows : Rule Bool 2 (fun _ : Fin 1 => 2) where
  body i := if i=0 then [.inr a] else [.inr b]
  positive i := by split <;> exact List.cons_ne_nil _ _
  linear := by decide

private def grouped : Cuts 2 := fun _ => false
private def separate : Cuts 2 := fun _ => true

example : childFan twoRows grouped (0 : Fin 1)=1 := by decide
example : childFan twoRows separate (0 : Fin 1)=2 := by decide
#check rule_evaluation
#check Whole.forward
#check Whole.backward
#check counted_thickness_from_short
#check Whole.nonadjacency_normal_form
