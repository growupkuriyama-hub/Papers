import P11.TwoTrackSurveyRemember

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape

private def lane (x y : Fin 2) (odd counted : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=42 then Counter.marker
  else if 2≤p ∧ p<42 then
    let j := (p-2)%8
    let v : ℕ := if odd then
      (if j=0 then 1 else if j=1 then 0 else if j=2 then x.val else
        if j=3 then (if counted then 8 else 7) else if j=5 then y.val else 7)
      else if j=1 then 0 else if j=2 then 2 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (mode : Query) (x y : Fin 2) (want : Bool) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun a b => a==1 && b==0
  let s : Fin 2 := 1
  let z : Fin 2 := 0
  let M := compile mode.observedInclude
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let start := encode (mode.observeStart (12 : Fin (Wide.graphSize s z+2)) 1
    (PreservedStride.weave (lane x y false false) (lane x y true false)))
  let step := unboundedStep M inp
  let finish p :=
    match p with
    | some (some (c,_,_,_)) =>
      match phaseCodec _ c with
      | .inl v => mode.observedExit v
      | _ => false
    | _ => false
  let p := (List.range 40000).foldl (fun p tick =>
    let u := if finish p then p else step p 0
    match u with
    | some (some (q,i,j,t)) =>
      if tick%72=0 then
        let buf := (List.range 175).toArray.map t
        some (some (q,i,j,fun k => buf[k]?.getD false))
      else u
    | _ => u) start
  match p with
  | some (some (q,_,j,t)) =>
    (match phaseCodec _ q with
      | .inl c => c==rightPC (rightPC (mode.resultPC want))
      | _ => false) && j==6 &&
      (List.range 43).all (fun k =>
        t (4*k+2)==(lane x y true true k).1 && t (4*k+3)==(lane x y true true k).2)
  | _ => false

example : check .target 1 1 true=true := by native_decide
example : check .target 1 0 false=true := by native_decide
example : check .edge 1 0 true=true := by native_decide
example : check .target 0 0 true=false := by native_decide

private def checkRemember (mode : Query) (y : Fin 2) (already want : Bool) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun a b => a==1 && b==0
  let s : Fin 2 := 1
  let z : Fin 2 := 0
  let x : Fin 2 := 1
  let M := compile mode.rememberInclude
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let override r flag :=
    if 2≤r ∧ r<42 ∧ (r-2)%8=4 then Counter.payload flag else lane x y true false r
  let start := encode (mode.rememberStart (12 : Fin (Wide.graphSize s z+2)) 1
    (PreservedStride.weave (lane x y false false) (fun k => override k already)))
  let step := unboundedStep M inp
  let finish p :=
    match p with
    | some (some (c,_,_,_)) =>
      match phaseCodec _ c with
      | .inl v => mode.rememberExit v
      | _ => false
    | _ => false
  let p := (List.range 40000).foldl (fun p tick =>
    let u := if finish p then p else step p 0
    match u with
    | some (some (q,i,j,t)) =>
      if tick%72=0 then
        let buf := (List.range 175).toArray.map t
        some (some (q,i,j,fun k => buf[k]?.getD false))
      else u
    | _ => u) start
  let expected r :=
    if 2≤r ∧ r<42 ∧ (r-2)%8=4 then Counter.payload (want || already) else lane x y true true r
  match p with
  | some (some (q,_,j,t)) =>
    (match phaseCodec _ q with
      | .inl c => c==rightPC (rememberedPC want)
      | _ => false) && j==6 &&
      (List.range 43).all (fun k =>
        t (4*k+2)==(expected k).1 && t (4*k+3)==(expected k).2)
  | _ => false

example : checkRemember .target 1 false true=true := by native_decide
example : checkRemember .target 0 false false=true := by native_decide
example : checkRemember .target 0 true false=true := by native_decide
example : checkRemember .edge 0 false true=true := by native_decide
