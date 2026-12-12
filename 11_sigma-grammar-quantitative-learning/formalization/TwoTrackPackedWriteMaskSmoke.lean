import P11.TwoTrackPackedWriteMask

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged

private def lane (j : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let x := if odd then
      (if col=2 then j else 15)
      else if col=1 then 0 else if col=2 then 9 else 7
    Counter.payload (x.testBit ((p-2)/8))
  else blank

private def check (j want : ℕ) : Bool :=
  let m := compile (bitMaskCommand indexSlot querySlot)
  let step := unboundedStep m (Fin.elim0 (α:=Bool))
  let t := PreservedStride.weave (lane j false) (lane j true)
  let initial := encode (bitMaskStart indexSlot querySlot (1 : Fin 2) 1 t)
  let wanted := encode (bitMaskDone indexSlot querySlot (1 : Fin 2) 1 t)
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl q => bitMaskExit q
      | _ => false
    | _ => false
  let p := (List.range 16000).foldl (fun p tick =>
    let u := if finished p then p else step p 1
    match u with
    | some (some (q,i,j,t)) =>
      if tick%72=0 then
        let buf := (List.range 145).toArray.map t
        some (some (q,i,j,fun k => buf[k]?.getD false))
      else u
    | _ => u) initial
  match p,wanted with
  | some (some (q,i,j,t)),some (some (e,ii,jj,u)) =>
    finished p && q==e && i==ii && j==jj &&
    (List.range 36).all (fun k =>
      if 2≤k ∧ k<34 ∧ (k-2)%8==5 then
        let cell := Counter.payload (want.testBit ((k-2)/8))
        t (4*k+2)==cell.1 && t (4*k+3)==cell.2
      else if 2≤k ∧ k<34 ∧ (k-2)%8==2 then true
      else (t (4*k+2)==u (4*k+2)) && (t (4*k+3)==u (4*k+3)))
  | _,_ => false

example : check 0 1=true := by native_decide
example : check 1 2=true := by native_decide
example : check 3 8=true := by native_decide
example : check 3 4=false := by native_decide
