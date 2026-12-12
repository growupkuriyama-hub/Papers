import P11.TwoTrackCensusReturn

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open P11.FixedTyping.LabelledGraph

private def driver : CommandLoop.Driver 2 2 1 1 where
  cmd _ :=
    { initial := 0
      action p _ t _ :=
        if p=0 then .next 1 (Counter.payload true) .stay .stay else .next 1 t .stay .stay }
  entry := 0
  returned _ s := if s=1 then some 0 else none
  branch p _ _ _ _ := if p=0 then .next 1 .stay .right else .accept

private def inp : Fin 0 → Bool := Fin.elim0

private def test (steps : ℕ) : Bool :=
  let M := AcceptReturn.program (CommandLoop.program driver)
  let x := read (step M inp) (initial M) (List.replicate steps 0)
  match x with
  | some (some (p,i,j,t)) =>
    AcceptReturn.exit p && i==0 && j==1 && t 0==Counter.payload true &&
      t 1==Counter.payload true && t 2==blank
  | _ => false

example : test 4=true := by native_decide
example : test 3=false := by native_decide

open SurveyTape CommandLoop

private def graphLane (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=42 then Counter.marker
  else if 2≤p ∧ p<42 then
    let j := (p-2)%8
    let v : ℕ := if odd then
      (if j=0 ∨ j=7 then 1 else if j=2 then 2 else 0)
      else if j=1 then 0 else if j=2 then 2 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def censusTest (want : Bool) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun _ _ => false
  let D := Flagged.driver .target want
  let M := compile (Flagged.returning .target want)
  let inp := Wide.graphInput (Wide.graphArc A) (1 : Fin 2) 0
  let s₀ := encode (Flagged.returningStart .target want 0 0 1
    (PreservedStride.weave (graphLane false) (graphLane true)))
  let step := unboundedStep M inp
  let decodePC q := phaseCodec (4*Flagged.ctl .target+1) q
  let dispatching s :=
    match s with
    | some (some (p,_,_,_)) =>
      match decodePC p with
      | .inr (.inl (q,_)) =>
        match (finSumFinEquiv (m:=4*Flagged.ctl .target) (n:=1)).symm q with
        | .inl v =>
          let u := (finProdFinEquiv (m:=4) (n:=Flagged.ctl .target)).symm v
          u.1==0 && D.returned u.1 u.2 == some 0
        | _ => false
      | _ => false
    | _ => false
  let finished s :=
    match s with
    | some (some (p,_,_,_)) =>
      match decodePC p with
      | .inl q => AcceptReturn.exit q
      | _ => false
    | _ => false
  let (p,_,ok) := (List.range 40000).foldl (fun (p,j,ok) tick =>
    let d := dispatching p
    let u := if finished p then p else step p (if d && j=0 then 1 else 0)
    let v := match u with
      | some (some (s,i,k,t)) =>
        if tick%72=0 then
          let buf := (List.range 175).toArray.map t
          some (some (s,i,k,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,j+(if d then 1 else 0),ok && decide (workHead u<175))) (s₀,0,true)
  match p with
  | some (some (_,_,j,t)) =>
    finished p && ok && j==6 &&
    (List.range 43).all (fun k =>
      if 2≤k ∧ k<42 ∧ ((k-2)%8==2 || (k-2)%8==3 || (k-2)%8==4) then true
      else t (4*k+2)==(graphLane true k).1 && t (4*k+3)==(graphLane true k).2)
  | _ => false

example : censusTest false=true := by native_decide
example : censusTest true=false := by native_decide
