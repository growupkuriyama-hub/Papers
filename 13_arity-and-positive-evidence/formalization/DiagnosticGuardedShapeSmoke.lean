import P13.PhysicalCounting.DiagnosticGuardedShape

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack

private def setExit : Source 2 1 :=
  ⟨0,fun _ _ v _ => .next 1 v .stay .stay⟩
private def acceptAny : Source 1 2 :=
  ⟨0,fun _ _ _ _ => .accept⟩

private def reached (gate : Bool) : Bool :=
  let m := guardedCall setExit acceptAny (fun p => p=1) (fun _ => gate) (fun _ => 0)
  let x : Fin 0→Bool := fun p => Fin.elim0 p
  match read (unboundedStep m x) (unboundedStart m) (List.replicate 32 0) with
  | none => true
  | _ => false

#guard reached true
#guard !(reached false)
#check @P13.Diagnostics.Indexed.PhysicalAdapter.compiled_blank_shape_guarded
