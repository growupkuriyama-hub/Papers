import P11.TwoTrackPackWriteKeepIndex

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged Outgoing

private def cell (i : Fin 5) : Fin slots := ⟨2*(i.val+2)+1,by
  have := i.isLt
  change 2*(i.val+2)+1<16
  omega⟩

private def patch : PatchSlots where
  col := cell
  injective := by
    intro x y h
    apply Fin.ext
    have he := congrArg Fin.val h
    change 2*(x.val+2)+1=2*(y.val+2)+1 at he
    omega
  notZero := by decide
  notDim := by decide

private def addressed : AddressedPatch where
  patch := patch
  width := ⟨15,by decide⟩
  widthAway := by decide

private def stable : StableAddress addressed where
  original := ⟨4,by decide⟩
  separate := by decide

private def lane (word j : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let x := if odd then
      (if col=2 then 15 else if col=6 then word else if col=7 then 3 else 15)
      else if col=1 then 0 else if col=2 then j else 7
    Counter.payload (x.testBit ((p-2)/8))
  else blank

private def check (word j : ℕ) (b : Bool) (want : ℕ) : Bool :=
  let m := compile (stablePatchCommand addressed stable b)
  let step := unboundedStep m (Fin.elim0 (α:=Bool))
  let t := PreservedStride.weave (lane word j false) (lane word j true)
  let initial := encode (stablePatchStart addressed stable (1 : Fin 2) 1 t)
  let wanted := encode (stablePatchDone addressed b (1 : Fin 2) 1 t)
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl q => stablePatchExit q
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
      (t (4*k)==u (4*k)) && (t (4*k+1)==u (4*k+1))) &&
    (List.range 36).all (fun k =>
      if 2≤k ∧ k<34 ∧ (k-2)%8==6 then
        let cell := Counter.payload (want.testBit ((k-2)/8))
        t (4*k+2)==cell.1 && t (4*k+3)==cell.2
      else if 2≤k ∧ k<34 ∧ 2≤(k-2)%8 ∧ (k-2)%8≤5 then true
      else (t (4*k+2)==u (4*k+2)) && (t (4*k+3)==u (4*k+3)))
  | _,_ => false

example : check 13 1 true 15=true := by native_decide
example : check 13 2 false 9=true := by native_decide
example : check 13 3 true 13=true := by native_decide
example : check 13 2 false 13=false := by native_decide
