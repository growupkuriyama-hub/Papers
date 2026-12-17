import P11.TwoTrackRoundQuery

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged

private def lane (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=42 then Counter.marker
  else if 2≤p ∧ p<42 then
    let j := (p-2)%8
    let v := if odd then
      (if j=0 ∨ j=7 then 1 else if j=6 then 9 else if j=2 ∨ j=3 ∨ j=4 then 7 else 0)
      else if j=1 then 0 else if j=2 then 2 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (f edge : Bool) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun x y => edge && x==1 && y==0
  let D := Flagged.driver .edge f
  let M := compile (roundCheck f)
  let inp := Wide.graphInput (Wide.graphArc A) (1 : Fin 2) 0
  let step := unboundedStep M inp
  let initial := encode (roundCheckStart 0 1 (PreservedStride.weave (lane false) (lane true)))
  let dispatching u :=
    match u with
    | some (some (p,_,_,_)) =>
      match phaseCodec roundCheckSize p with
      | .inr (.inl (s,_)) =>
        match (finSumFinEquiv (m:=4*Wide.size slots) (n:=4*ctl .edge+1)).symm s with
        | .inr p =>
          match (finSumFinEquiv (m:=4*ctl .edge) (n:=1)).symm p with
          | .inl c =>
            let r := (finProdFinEquiv (m:=4) (n:=ctl .edge)).symm c
            r.1==0 && D.returned r.1 r.2==some 0
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  let finished u :=
    match u with
    | some (some (q,_,_,_)) =>
      match phaseCodec roundCheckSize q with
      | .inl c => roundCheckExit c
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
    (v,j+(if d then 1 else 0),ok && decide (workHead u<175))) (initial,0,true)
  match p with
  | some (some (_,_,j,t)) =>
    finished p && ok && j==6 &&
    (List.range 43).all (fun k =>
      if 2≤k ∧ k<42 ∧ ((k-2)%8==2 || (k-2)%8==3 || (k-2)%8==4) then true
      else t (4*k+2)==(lane true k).1 && t (4*k+3)==(lane true k).2)
  | _ => false

example : check true true=true := by native_decide
example : check false false=true := by native_decide
example : check false true=false := by native_decide
example : check true false=false := by native_decide
