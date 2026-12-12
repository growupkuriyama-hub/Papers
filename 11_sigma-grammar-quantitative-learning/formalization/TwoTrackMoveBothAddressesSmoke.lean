import P11.TwoTrackMoveBothAddresses

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged Outgoing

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

private def lane (x i j st : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let v := if odd then
      (if col=0 then i else if col=1 then 3 else if col=6 then x else if col=7 then 3 else 15)
      else if col=1 then 0 else if col=4 then j else if col=3 then 3 else if col=7 then st else 7
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (di dw : Direction) (i j : ℕ) (fi fj : Bool) (i' j' : ℕ) : Bool :=
  let m := compile (bothMoves heads di dw)
  let step := unboundedStep m (fun (_ : Fin 2) => false)
  let t := PreservedStride.weave (lane 13 i j 9 false) (lane 13 i j 9 true)
  let u := PreservedStride.weave (lane 13 i' j' 9 false) (lane 13 i' j' 9 true)
  let initial := encode (bothMovesStart heads di (1 : Fin 4) 1 t)
  let wanted := encode (bothMovesDone heads dw fi fj (1 : Fin 4) 1 u)
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl q => bothMovesExit q
      | _ => false
    | _ => false
  let p := (List.range 4000).foldl (fun p tick =>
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
    (List.range 145).all (fun k => t k==u k)
  | _,_ => false

example : check .right .right 1 2 true true 2 3=true := by native_decide
example : check .left .left 0 2 false true 0 1=true := by native_decide
example : check .stay .right 0 3 true false 0 3=true := by native_decide
example : check .left .right 0 3 false false 0 3=true := by native_decide
example : check .left .right 0 3 true true 0 3=false := by native_decide
