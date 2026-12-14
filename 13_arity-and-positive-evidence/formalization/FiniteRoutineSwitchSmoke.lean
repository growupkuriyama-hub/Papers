import P13.PhysicalCounting.FiniteRoutineSwitch

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.Indexed.PhysicalAdapter

private def job (n : ℕ) (f : Bool) : AlignedRoutine where
  control := n+2
  code := ⟨0,fun _ _ _ _ => .next 1 (Counter.payload f) .stay .stay⟩
  stop := fun p => p==1

private def menu := [job 1 false,job 7 true,job 2 false]

private def readMenu (j : Fin 3) (expected : Bool) : Bool :=
  let tag := fun p : Fin 3 => p
  let selector : Source 3 1 := ⟨j,fun _ _ _ _ => .reject⟩
  let Q := taggedRoutineSwitch selector (fun _ => true) menu tag
  let x := fun i : Fin 0 => Fin.elim0 i
  let start := alignedAt Q.code.initial 0 0 (fun _ => blank)
  let out := step Q.code x (step Q.code x start 0) 0
  match out with
  | some (some (p,i,k,t)) => Q.stop p && i.val==0 && k==0 && t 0==Counter.payload expected
  | _ => false

example : readMenu 0 false=true := by native_decide
example : readMenu 1 true=true := by native_decide
example : readMenu 2 false=true := by native_decide
example : readMenu 1 false=false := by native_decide

#check @tagged_routine_switch_first
