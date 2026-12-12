import P11.TwoTrackSurveyRegisters

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape

private def stored (p : ℕ) : ℕ := (p+3)%8
private def replacement (p : ℕ) : ℕ :=
  if p=(ev Outgoing.rowSlot).val then stored sourceSlot.val
  else if p=(ev Outgoing.fuel).val then stored depthSlot.val
  else if p=(ev Outgoing.target).val then stored indexSlot.val else stored p

private def make (what : ℕ → ℕ) (p : ℕ) : Symbol :=
  if p=0 ∨ p=49 then Counter.marker
  else if p<49 then Counter.payload ((what ((p-1)%16)).testBit ((p-1)/16))
  else blank

private def check : Bool :=
  let M := compile (Wide.drive setupDriver)
  let inp : Fin 1 → Bool := fun _ => true
  let st := encode (Wide.driveStart setupDriver 0 (1 : Fin 3) 1 (make stored))
  let step := unboundedStep M inp
  let done s :=
    match s with
    | some (some (p,_,_,_)) =>
      match phaseCodec (4*Wide.size slots) p with
      | .inl a => Wide.nodeExit (C:=slots) setupExit a
      | _ => false
    | _ => false
  let (p,ok) := (List.range 2500).foldl (fun (p,ok) tick =>
    let u := if done p then p else step p 0
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%64=0 then
          let buf := (List.range 104).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u≤99))) (st,true)
  match p with
  | some (some (_,i,j,t)) =>
    done p && ok && i.val==1 && j==2 &&
      (List.range 102).all (fun k => t k==pack (make replacement) k)
  | _ => false

example : check=true := by native_decide
