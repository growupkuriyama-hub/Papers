import P11.TwoTrackLengthLink

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.Complexity.WorkTape.TwoTrack.Length
open P11.FixedTyping.LabelledGraph

private def oddCaller : Source 2 2 where
  initial := 0
  action s x b a :=
    if s=0 then
      if x=.rightEnd ∧ b=Counter.marker then .next 1 b .stay .right else .reject
    else if b=Counter.payload true ∧ a=1 then .accept else .reject

private def run (n : ℕ) (a : Fin 2) : Bool :=
  let m := compile (withLength oddCaller)
  (read (unboundedStep m (fun _ : Fin n => true)) (unboundedStart m)
    (List.replicate (4*(n*(2*width n+4)+6)) a)).isNone

example : run 0 1 = false := by native_decide
example : run 3 1 = true := by native_decide
example : run 3 0 = false := by native_decide
example : run 4 1 = false := by native_decide

-- Changing all choices up to the handoff does not change the length.
-- Only the caller's final choice must remain 1.
example : (read (unboundedStep (compile (withLength oddCaller)) (fun _ : Fin 3 => false))
    (unboundedStart (compile (withLength oddCaller)))
    (expand (List.replicate 21 (0 : Fin 2) ++ [1]))).isNone = true := by native_decide
