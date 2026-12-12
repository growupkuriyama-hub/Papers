import P11.TwoTrackApplyLiveInstruction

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

private def heads : TwoHeadSlots where
  inputIndex := ⟨1,by decide⟩
  workIndex := ⟨8,by decide⟩
  inputLimit := ⟨3,by decide⟩
  workLimit := ⟨6,by decide⟩
  distinct := by decide
  inputBelow := by decide
  inputZero := by decide
  inputDim := by decide
  workZero := by decide
  workDim := by decide

private def env : LiveUpdateLayout where
  tape := addressed
  heads := heads
  state := ⟨14,by decide⟩
  hWork := by decide
  hInput := by decide
  hInLimit := by decide
  hWorkLimit := by decide
  stateZero := by decide
  stateDim := by decide
  stateInput := by decide
  stateWork := by decide
  stateInputLim := by decide
  stateWorkLim := by decide
  stateTape := by decide

private def lane (x i j st : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let v := if odd then
      (if col=0 then i else if col=1 then 3 else if col=6 then x else if col=7 then 3 else 15)
      else if col=1 then 0 else if col=4 then j else if col=3 then 3 else if col=7 then st else 7
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (di dw : Direction) (i j : ℕ) (b fi fj : Bool) (i' j' want : ℕ) : Bool :=
  let m := compile (liveUpdate env 2 b di dw)
  let step := unboundedStep m (fun (_ : Fin 2) => false)
  let t := PreservedStride.weave (lane 13 i j 9 false) (lane 13 i j 9 true)
  let u := PreservedStride.weave (lane want i' j' 2 false) (lane want i' j' 2 true)
  let initial := encode (liveUpdateStart (v:=2) env (1 : Fin 4) 1 t)
  let wanted := encode (liveUpdateDone (v:=2) env dw fi fj (1 : Fin 4) 1 u)
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl q => liveUpdateExit (v:=2) q
      | _ => false
    | _ => false
  let p := (List.range 20000).foldl (fun p tick =>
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
      if 2≤k ∧ k<34 ∧ 2≤(k-2)%8 ∧ (k-2)%8≤5 then true
      else (t (4*k+2)==u (4*k+2)) && (t (4*k+3)==u (4*k+3)))
  | _,_ => false

example : check .right .right 1 2 false true true 2 3 9=true := by native_decide
example : check .left .right 0 3 true false false 0 3 13=true := by native_decide
example : check .stay .left 1 2 false true true 1 1 9=true := by native_decide
example : check .right .right 1 2 false true true 2 3 5=false := by native_decide
