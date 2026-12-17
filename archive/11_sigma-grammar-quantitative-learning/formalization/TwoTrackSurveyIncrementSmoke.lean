import P11.TwoTrackSurveyIncrement

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape

private def bank (isOdd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let j := (p-2)%8
    let v : ℕ := if isOdd then
      (if j=0 ∨ j=1 then 1 else if j=2 then 0 else 7)
      else if j=1 then 0 else if j=2 then 2 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (good : Bool) (a : Fin 2) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun p q => good && p==1 && q==0
  let M := compile includeVertex
  let inp := Wide.graphInput (Wide.graphArc A) 1 0
  let start := encode (includeStart (8 : Fin (Wide.graphSize (1 : Fin 2) 0+2)) 1
    (PreservedStride.weave (bank false) (bank true)))
  let step := unboundedStep M inp
  let done s :=
    match s with
    | some (some (c,_,_,_)) =>
      match phaseCodec includeSize c with
      | .inl p => includeExit p
      | _ => false
    | _ => false
  let (p,ok) := (List.range 25000).foldl (fun (p,ok) tick =>
    let u := if done p then p else step p a
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%72=0 then
          let buf := (List.range 140).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u≤139))) (start,true)
  let expected k := if 2≤k ∧ k<34 ∧ (k-2)%8=3 then
    Counter.payload ((8 : ℕ).testBit ((k-2)/8)) else bank true k
  match p with
  | some (some (_,_,j,t)) =>
    done p && ok && j==6 && (List.range 35).all
      (fun k => t (4*k+2)==(expected k).1 && t (4*k+3)==(expected k).2)
  | _ => false

example : check true 0=true := by native_decide
example : check false 0=false := by native_decide
example : check true 1=false := by native_decide
