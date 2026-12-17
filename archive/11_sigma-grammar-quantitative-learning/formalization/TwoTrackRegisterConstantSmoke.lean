import P11.TwoTrackRegisterConstant

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged Outgoing

private def addr : Fin slots := ⟨5,by decide⟩

private def lane (idx maxIndex : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let x := if odd then (if col=2 then idx else if col=3 then maxIndex else 7)
      else if col=1 then 0 else 11
    Counter.payload (x.testBit ((p-2)/8))
  else blank

private def check (v idx expected : ℕ) : Bool :=
  let m := compile (constAddressCommand v addr)
  let run := unboundedStep m (fun x : Fin 0 => x.elim0)
  let t := PreservedStride.weave (lane idx 7 false) (lane idx 7 true)
  let t' := PreservedStride.weave (lane expected 7 false) (lane expected 7 true)
  let initial := encode (constAddressForm v addr (constAddress v addr).entry (0 : Fin 2) 1 t)
  let wanted := encode (constAddressForm v addr ⟨v+1,by omega⟩ (0 : Fin 2) 1 t')
  let finished p :=
    match p with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl pc => Wide.nodeExit constAddressExit pc
      | _ => false
    | _ => false
  let p := (List.range 20000).foldl (fun p tick =>
    let u := if finished p then p else run p 1
    match u with
    | some (some (q,i,j,t)) =>
      if tick%72=0 then
        let buf := (List.range 145).toArray.map t
        some (some (q,i,j,fun k => buf[k]?.getD false))
      else u
    | _ => u) initial
  match p,wanted with
  | some (some (pc,i,j,t)),some (some (pc',i',j',t')) =>
    finished p && pc==pc' && i==i' && j==j' &&
      (List.range 145).all (fun x => t x==t' x)
  | _,_ => false

example : check 0 13 0=true := by native_decide
example : check 1 13 1=true := by native_decide
example : check 5 13 5=true := by native_decide
example : check 15 0 15=true := by native_decide
example : check 5 13 13=false := by native_decide
