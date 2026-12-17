import P11.TwoTrackRegisterMove

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged Outgoing

private def addr : Fin slots := ⟨5,by decide⟩
private def limit : Fin slots := ⟨7,by decide⟩

private def lane (idx maxIndex : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let x := if odd then (if col=2 then idx else if col=3 then maxIndex else 7)
      else if col=1 then 0 else 11
    Counter.payload (x.testBit ((p-2)/8))
  else blank

private def check (d : Direction) (maxIndex idx : ℕ) (ok : Bool) (result : ℕ) : Bool :=
  let m := compile (addressMoveCommand d limit addr)
  let run := unboundedStep m (fun x : Fin 0 => x.elim0)
  let t := PreservedStride.weave (lane idx maxIndex false) (lane idx maxIndex true)
  let t' := PreservedStride.weave (lane result maxIndex false) (lane result maxIndex true)
  let initial := encode (addressMoveForm d limit addr 0 (0 : Fin 2) 1 t)
  let wanted := encode (addressMoveForm d limit addr (if ok then 2 else 3) (0 : Fin 2) 1 t')
  let finished p :=
    match p with
    | some (some (q,_,_,_)) =>
      match phaseCodec _ q with
      | .inl pc => addressMoveStop pc
      | _ => false
    | _ => false
  let p := (List.range 2000).foldl (fun p tick =>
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

example : check .right 3 3 false 3=true := by native_decide
example : check .left 3 0 false 0=true := by native_decide
example : check .stay 3 3 true 3=true := by native_decide
example : check .right 3 2 true 3=true := by native_decide
example : check .left 3 3 true 2=true := by native_decide
example : check .right 0 0 false 0=true := by native_decide
example : check .right 3 3 true 0=false := by native_decide
