import P11.TwoTrackInputSeek

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.Counter
open P11.FixedTyping.LabelledGraph

private def input : Fin 2 → Bool := fun i => i.val=1
private def frame (offset j : ℕ) : Symbol :=
  if j=2 ∨ j=6 then marker
  else if 2<j ∧ j<6 then payload (offset.testBit (j-3))
  else if j=7 then payload true else blank

private def run (i : Fin 4) (offset : ℕ) : UnboundedState (controlSize (5+4)) 2 :=
  read (unboundedStep (compile seek) input)
    (encode (mapConfig leftPC (live scanPC i 3 (frame offset)))) (List.replicate 200 0)

private def observedAt (p : UnboundedState (controlSize (5+4)) 2) :
    Option (ℕ × ℕ × ℕ × Symbol) :=
  match p with
  | some (some (s,i,j,t)) => some (s.val,i.val,j,(t 14,t 15))
  | _ => none

private def expect (x : InputSymbol) (i : ℕ) : Option (ℕ × ℕ × ℕ × Symbol) :=
  some (((phaseCodec (5+4)).symm (aligned (rightPC (symbolPC x)))).val,i,4,payload true)

example : observedAt (run 0 0) = expect .leftEnd 0 := by native_decide
example : observedAt (run 0 1) = expect (.bit false) 1 := by native_decide
example : observedAt (run 0 2) = expect (.bit true) 2 := by native_decide
example : observedAt (run 0 3) = expect .rightEnd 3 := by native_decide
example : observedAt (run 1 1) = expect (.bit true) 2 := by native_decide
-- The right end marker is a valid address, but its successor rejects.
example : (run 0 4).isSome=true ∧ (run 0 4).join.isNone=true := by native_decide

private def absoluteRun : UnboundedState (controlSize (2+(5+4))) 2 :=
  read (unboundedStep (compile absoluteSeek) input)
    (encode (mapConfig leftPC (some (some (0,3,3,frame 1))) : Config (2+(5+4)) 2))
    (List.replicate 200 0)

-- Index one means the first data bit, even when the input head starts at the right end.
example : (match absoluteRun with
    | some (some (s,i,j,_)) => some (s.val,i.val,j)
    | _ => none) =
    some (((phaseCodec (2+(5+4))).symm
      (aligned (rightPC (rightPC (symbolPC (.bit false)))))).val,1,4) := by native_decide
