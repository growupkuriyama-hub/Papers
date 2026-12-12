import P11.TwoTrackBankLink

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph

private def caller : Source 6 2 where
  initial := 0
  action s x b a :=
    if h : s.val<4 then
      if x=.rightEnd ∧ b=Counter.marker then .next ⟨s.val+1,by omega⟩ b .stay .right
      else .reject
    else if s=4 then
      if b=Counter.payload true then .next 5 b .stay .right else .reject
    else if b=Counter.payload false ∧ a=1 then .accept else .reject

private def check (n : ℕ) (a : Fin 2) : Bool :=
  let w := Length.width n
  let m := compile (RowStride.withBank caller 2)
  let step := unboundedStep m (fun _ : Fin n => true)
  let bound := 8*(w+2)-1
  let fuel := 4*(16*(n*(2*w+4)+3)+7)
  let p₀ := unboundedStart m (n:=n)
  let result := (List.replicate fuel a).foldl
    (fun (p,ok) c => let p' := step p c; (p',ok && decide (workHead p'≤bound))) (p₀,true)
  result.1.isNone && result.2

-- The caller first traverses the four markers, then checks the length
-- column against a distinct, zeroed scratch column.
example : check 0 1 = false := by native_decide
example : check 1 1 = true := by native_decide
example : check 2 1 = false := by native_decide
example : check 3 1 = true := by native_decide
example : check 3 0 = false := by native_decide
