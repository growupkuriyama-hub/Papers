import P11.TwoTrackSelectRegisterBit

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged

private def lane (v j : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let x := if odd then
      (if col=2 then 3-j else if col=5 then v else 15)
      else if col=1 then 0 else if col=2 then 9 else 7
    Counter.payload (x.testBit ((p-2)/8))
  else blank

private def check (v j : ℕ) (want : Bool) : Bool :=
  let M := compile (selectBitCommand indexSlot querySlot)
  let step := unboundedStep M (Fin.elim0 (α:=Bool))
  let t := PreservedStride.weave (lane v j false) (lane v j true)
  let initial := encode (selectBitStart indexSlot querySlot (1 : Fin 2) 1 t)
  let desired := encode (selectBitDone indexSlot querySlot want (1 : Fin 2) 1 t)
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl q => selectBitExit q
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
  match p,desired with
  | some (some (q,i,j,t)),some (some (e,ii,jj,u)) =>
    finished p && q==e && i==ii && j==jj &&
    (List.range 36).all (fun k =>
      if 2≤k ∧ k<34 ∧ ((k-2)%8==2 || (k-2)%8==5) then true
      else (t (4*k+2)==u (4*k+2)) && (t (4*k+3)==u (4*k+3)))
  | _,_ => false

example : check 10 0 false=true := by native_decide
example : check 10 1 true=true := by native_decide
example : check 10 2 false=true := by native_decide
example : check 10 3 true=true := by native_decide
example : check 10 2 true=false := by native_decide
