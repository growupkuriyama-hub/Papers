import P11.TwoTrackOrdinalSurvey

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape CommandLoop

private def bank (expected : ℕ) (odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=42 then Counter.marker
  else if 2≤p ∧ p<42 then
    let j := (p-2)%8
    let v : ℕ := if odd then
      (if j=0 then 1 else if j=2 then 2 else if j=7 then expected else 0)
      else if j=1 then 0 else if j=2 then 2 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

/-- Test a fixed pair of scan choices. The walk takes the default
choice; at depth zero it must match the claimed ordinal immediately. -/
private def check (expected : ℕ) (hi lo : Bool) : Bool :=
  let A : Fin 2 → Fin 2 → Bool := fun _ _ => false
  let M := compile (program scanDriver)
  let inp := Wide.graphInput (Wide.graphArc A) (1 : Fin 2) 0
  let start := encode (mapConfig (pc (0 : Fin 3)) (scanStart 0 0 1
    (PreservedStride.weave (bank expected false) (bank expected true))))
  let step := unboundedStep M inp
  let dispatching s :=
    match s with
    | some (some (p,_,_,_)) =>
      match phaseCodec _ p with
      | .inr (.inl (q,_)) =>
        let u := (finProdFinEquiv (m:=3) (n:=scanControlSize)).symm q
        u.1==0 && scanDriver.returned u.1 u.2 == some 0
      | _ => false
    | _ => false
  let (p,_,ok) := (List.range 25000).foldl (fun (p,j,ok) tick =>
    let d := dispatching p
    let choice : Fin 2 := if d && (if j=0 then hi else lo) then 1 else 0
    let u := step p choice
    let v := match u with
      | some (some (s,i,k,t)) =>
        if tick%72=0 then
          let buf := (List.range 175).toArray.map t
          some (some (s,i,k,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,j+(if d then 1 else 0),ok && decide (workHead u<175))) (start,0,true)
  p.isNone && ok

example : check 1 true false=true := by native_decide
example : check 1 false true=false := by native_decide
example : check 2 true false=false := by native_decide
example : check 0 false false=true := by native_decide
