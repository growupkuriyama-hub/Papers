import P11.TwoTrackCounterSweep

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.Counter

private def tape (a b c : Bool) (j : ℕ) : Symbol :=
  if j=2 ∨ j=6 then marker
  else if j=3 then payload a
  else if j=4 then payload b
  else if j=5 then payload c
  else if j=1 ∨ j=7 then payload true
  else blank

private def replay (M : Source 5 1) (a b c : Bool) : UnboundedState (controlSize 5) 1 :=
  read (unboundedStep (compile M) (fun _ : Fin 1 => true))
    (encode (live scanPC 1 3 (tape a b c))) (List.replicate 32 0)

private def observe (p : UnboundedState (controlSize 5) 1) :
    Option (ℕ × ℕ × ℕ × List Symbol) :=
  match p with
  | some (some (s,i,h,t)) => some (s.val,i.val,h,
      [1,2,3,4,5,6,7].map (fun j => (t (2*j),t (2*j+1))))
  | _ => none

private def expected (flag a b c : Bool) : Option (ℕ × ℕ × ℕ × List Symbol) :=
  some (((phaseCodec 5).symm (aligned (donePC flag))).val,1,4,
    [payload true,marker,payload a,payload b,payload c,marker,payload true])

-- 3+1=4, borrow in 4-1=3, and both width-three wraparound boundaries.
example : observe (replay (program true) true true false) = expected false false false true := by native_decide
example : observe (replay (program false) false false true) = expected false true true false := by native_decide
example : observe (replay (program true) true true true) = expected true false false false := by native_decide
example : observe (replay (program false) false false false) = expected true true true true := by native_decide

-- Zero test does not rewrite the payload. Reset clears only this register.
example : observe (replay (sweep false) false false false) = expected false false false false := by native_decide
example : observe (replay (sweep false) false true false) = expected true false true false := by native_decide
example : observe (replay (sweep true) true false true) = expected false false false false := by native_decide

example : (ripple true []).1=true ∧ (ripple false []).1=true := by decide
