import P11.TwoTrackSurveyEdge

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape

private def bank (x y : Fin 2) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=42 then Counter.marker
  else if 2≤p ∧ p<42 then
    let j := (p-2)%8
    let v : ℕ := if odd then
      (if j=2 then x.val else if j=5 then y.val else 7)
      else if j=1 then 0 else if j=2 then 2 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (x y : Fin 2) (want : Bool) (choice : Fin 2) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun a b => a==1 && b==0
  let s : Fin 2 := 0
  let z : Fin 2 := 1
  let M := compile surveyEdge
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let start := encode (surveyEdgeStart (12 : Fin (Wide.graphSize s z+2)) 1
    (PreservedStride.weave (bank x y false) (bank x y true)))
  let step := unboundedStep M inp
  let finish p :=
    match p with
    | some (some (q,_,_,_)) =>
      match phaseCodec surveyEdgeSize q with
      | .inl c => surveyEdgeExit c
      | _ => false
    | _ => false
  let (p,ok) := (List.range 20000).foldl (fun (p,ok) tick =>
    let u := if finish p then p else step p choice
    let v := match u with
      | some (some (q,i,j,t)) =>
        if tick%72=0 then
          let buf := (List.range 175).toArray.map t
          some (some (q,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u<175))) (start,true)
  match p with
  | some (some (q,i,j,t)) =>
    (match phaseCodec surveyEdgeSize q with
      | .inl c => c==rightPC (Wide.graphReadPC (C:=slots) want)
      | _ => false) && i==Wide.graphDataAt s z x y && j==6 && ok &&
      (List.range 43).all (fun k =>
        t (4*k+2)==(bank x y true k).1 && t (4*k+3)==(bank x y true k).2)
  | _ => false

example : check 1 0 true 0=true := by native_decide
example : check 0 1 false 1=true := by native_decide
example : check 1 1 true 1=true := by native_decide
example : check 0 1 true 0=false := by native_decide
