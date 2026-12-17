import P11.TwoTrackFlaggedSurvey

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape CommandLoop

private def bank (query : Fin 2) (expected : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=42 then Counter.marker
  else if 2≤p ∧ p<42 then
    let j := (p-2)%8
    let v : ℕ := if odd then
      (if j=0 then 1 else if j=2 then 2 else if j=5 then query.val else if j=7 then expected else 0)
      else if j=1 then 0 else if j=2 then 2 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (mode : Query) (want edge : Bool) (query : Fin 2) (expected : ℕ) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun x y => edge && x==1 && y==0
  let D := Flagged.driver mode want
  let M := compile (program D)
  let inp := Wide.graphInput (Wide.graphArc A) (1 : Fin 2) 0
  let start := encode (mapConfig (pc (0 : Fin 4)) (Flagged.start mode want 0 0 1
    (PreservedStride.weave (bank query expected false) (bank query expected true))))
  let step := unboundedStep M inp
  let dispatching s :=
    match s with
    | some (some (p,_,_,_)) =>
      match phaseCodec _ p with
      | .inr (.inl (q,_)) =>
        let u := (finProdFinEquiv (m:=4) (n:=Flagged.ctl mode)).symm q
        u.1==0 && D.returned u.1 u.2 == some 0
      | _ => false
    | _ => false
  let (p,_,ok) := (List.range 40000).foldl (fun (p,j,ok) tick =>
    let d := dispatching p
    let u := step p (if d && j=0 then 1 else 0)
    let v := match u with
      | some (some (s,i,k,t)) =>
        if tick%72=0 then
          let buf := (List.range 175).toArray.map t
          some (some (s,i,k,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,j+(if d then 1 else 0),ok && decide (workHead u<175))) (start,0,true)
  p.isNone && ok

example : check .target true false 1 1=true := by native_decide
example : check .target false false 1 1=false := by native_decide
example : check .target false false 0 1=true := by native_decide
example : check .edge true true 0 1=true := by native_decide
example : check .edge false false 0 1=true := by native_decide
example : check .edge false false 0 2=false := by native_decide
