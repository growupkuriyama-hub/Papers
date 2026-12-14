import P13.PhysicalCounting.ImplicitGraphRecordSpec

open P11.Complexity.WorkTape
open P13.Diagnostics.ReachabilityDFA

private def machine : Program 1 1 := ⟨0,fun _ _ _ _ => .accept⟩
private def input (i : Fin 0) : Bool := Fin.elim0 i
private def arc := dagEdge (k:=0) machine input
private def goalVertex := dagLast 1 0 0
private def v (i : Fin 36) : Fin (width 1 0 0) := i

-- A real accepting edge and an idle edge both move one layer.
example : graphRecordBit .transition arc goalVertex (v 2) (v 6)=true := by native_decide
example : graphRecordBit .transition arc goalVertex (v 2) (v 8)=true := by native_decide

-- Neither an equal-layer idle step nor a rejecting step is allowed.
example : graphRecordBit .transition arc goalVertex (v 2) (v 2)=false := by native_decide
example : graphRecordBit .transition arc goalVertex (v 2) (v 7)=false := by native_decide

-- Acceptance is in the last layer at the actual accepting ordinal.
example : goalVertex.val=30 := by decide
example : graphRecordBit .finalFlag arc goalVertex (v 30) (v 0)=true := by native_decide
example : graphRecordBit .finalFlag arc goalVertex (v 0) (v 0)=false := by native_decide

#check @dag_transition_single_observation
#check @raw_standard_dfa_emptiness
#check @implicit_graph_logarithmic_bank
