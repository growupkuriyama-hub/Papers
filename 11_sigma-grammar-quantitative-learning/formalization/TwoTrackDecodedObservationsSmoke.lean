import P11.TwoTrackDecodedObservations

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

private def query : InputQuerySlots addressed where
  address := ⟨1,by decide⟩
  scratch := ⟨3,by decide⟩
  notZero := by decide
  notDim := by decide
  notAddress := by decide
  notIndex := by decide
  notWidth := by decide
  notTarget := by decide

private def ctrl : ControlObservationSlots query where
  counter := ⟨14,by decide⟩
  notZero := by decide
  notDim := by decide
  notAddress := by decide
  notIndex := by decide
  notWidth := by decide
  notTarget := by decide

private def lane (word j addr ordinal : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let x := if odd then
      (if col=0 then addr else if col=2 then j else if col=6 then word else if col=7 then 3 else 15)
      else if col=1 then 0 else if col=2 then 9 else if col=7 then ordinal else 7
    Counter.payload (x.testBit ((p-2)/8))
  else blank

private def input : Fin 2 → Bool := fun j => j.val==1

private def check (ordinal expectedTag : ℕ) (goal : Fin 4) (wantSymbol : InputSymbol) : Bool :=
  let word := 13
  let j := 1
  let wantBit := false
  let m := compile (decodedReadCommand 3 (by decide) ctrl.counter addressed query)
  let step := unboundedStep m input
  let t := PreservedStride.weave (lane word j goal.val ordinal false) (lane word j goal.val ordinal true)
  let initial := encode (decodedReadStart (q:=3) (by decide) ctrl.counter (3 : Fin 4) 1 t)
  let wanted := encode (decodedReadDone (decodedOrdinal 3 expectedTag) addressed wantBit goal 1 t)
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl q => decodedReadExit (q:=3) q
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
    finished p && q==e && i==ii && j==jj && decide (readInput input i=wantSymbol) &&
    (List.range 36).all (fun k =>
      if 2≤k ∧ k<34 ∧ ((k-2)%8==1 || (k-2)%8==4 || (k-2)%8==5) then true
      else (t (4*k+2)==u (4*k+2)) && (t (4*k+3)==u (4*k+3)))
  | _,_ => false

example : check 0 0 0 .leftEnd=true := by native_decide
example : check 2 2 2 (.bit true)=true := by native_decide
example : check 9 3 3 .rightEnd=true := by native_decide
example : check 9 2 2 (.bit true)=false := by native_decide
