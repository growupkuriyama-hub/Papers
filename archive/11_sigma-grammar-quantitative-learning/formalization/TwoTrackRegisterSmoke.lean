import P11.TwoTrackRegister

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.Register
open P11.FixedTyping.LabelledGraph

private def tape (width a b p : ℕ) : Symbol :=
  if p=3 ∨ p=4+2*width then Counter.marker
  else if 3<p ∧ p<4+2*width then
    Counter.payload (if (p-4)%2=0 then a.testBit ((p-4)/2) else b.testBit ((p-4)/2))
  -- Guards outside the frame must survive.
  else if p=2 ∨ p=5+2*width then Counter.payload true else blank

private def replay (m : Mode) (f : Bool) (width a b : ℕ) :
    UnboundedState (controlSize 10) 2 :=
  read (unboundedStep (compile (program m f)) (fun i : Fin 2 => i.val=1))
    (encode (live (scanPC f) 2 4 (tape width a b))) (List.replicate (16*width+8) 0)

private def check (m : Mode) (f : Bool) (width a b : ℕ) (g : Bool) (r : ℕ) : Bool :=
  match replay m f width a b with
  | some (some (s,i,j,u)) =>
    (s == (phaseCodec 10).symm (aligned (donePC g))) && (i.val==2) && (j==6) &&
    (List.range (2*(6+2*width))).all (fun p => u p==pack (tape width a r) p)
  | _ => false

example : check .copy false 3 2 7 false 2 = true := by native_decide
example : check .compare false 3 2 7 true 7 = true := by native_decide
example : check .compare false 3 2 2 false 2 = true := by native_decide
example : check .add false 3 3 6 true 1 = true := by native_decide
example : check .add true 3 2 3 false 6 = true := by native_decide
example : check .subtract false 3 6 1 true 3 = true := by native_decide
example : check .subtract true 3 2 6 false 3 = true := by native_decide
example : check .add true 0 0 0 true 0 = true := by native_decide
example : check .subtract false 0 0 0 false 0 = true := by native_decide

-- Missing a payload bit takes the actual rejecting branch.
example : (match read (unboundedStep (compile (program .copy false)) (fun _ : Fin 0 => false))
    (encode (live (scanPC false) 0 1
      (fun p => if p=0 then Counter.marker else blank))) (List.replicate 4 0) with
    | some none => true
    | _ => false) = true := by native_decide
