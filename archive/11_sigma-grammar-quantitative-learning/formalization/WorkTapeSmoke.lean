import P11.WorkTapeCounting

namespace P11.Complexity.WorkTape.Smoke

open P11.FixedTyping.LabelledGraph

private def M : Program 2 2 where
  initial := 0
  action p sym work a :=
    if p=0 then
      if a=0 then .reject else .next 1 true .right .stay
    else match sym with
      | .bit b => if b && work then .accept else .reject
      | _ => .reject

private def yes (_ : Fin 1) : Bool := true
private def no (_ : Fin 1) : Bool := false

private theorem acc : Accepts M yes 0 := ⟨[1,0],rfl⟩

example : ¬ TableCondition (reductionTable (k:=0) M yes) :=
  (accepts_iff_failure M yes).mp acc

-- A wrong first nondeterministic choice is rejected even on yes-input.
example : read (step (k:=0) M yes) (start M) [0,1,0] = reject := rfl

-- With false input, even the candidate accepting branch rejects.
example : read (step (k:=0) M no) (start M) [1,0] = reject := rfl

-- Toggling one packed bit cannot change the adjacent bit.
example : (packedWrite (k:=3) 5 1 true).val = 7 := by native_decide
example : (packedWrite (k:=3) 7 1 false).val = 5 := by native_decide
example : tapeCodec 3 5 1 = false := by native_decide
example : tapeCodec 3 5 2 = true := by native_decide

example : Fintype.card (State 2 1 0) = 14 := by decide

end P11.Complexity.WorkTape.Smoke
