import P11.TwoTrackLayerGuard

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged

private def lane (n d : ℕ) (after odd : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let j := (p-2)%8
    let v := if odd then
      (if j=1 then d else if j=2 && after then n-1 else 7)
      else if j=1 then 0 else if j=2 then n else 8
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (n d : ℕ) (want : Bool) : Bool :=
  let M := compile layerGuard
  let step := unboundedStep M (Fin.elim0 (α:=Bool))
  let initial := encode (guardStart (1 : Fin 2) 1
    (PreservedStride.weave (lane n d false false) (lane n d false true)))
  let expected := PreservedStride.weave (lane n d true false) (lane n d true true)
  let finished u :=
    match u with
    | some (some (p,_,_,_)) =>
      match phaseCodec _ p with
      | .inl q => layerGuardExit q
      | _ => false
    | _ => false
  let p := (List.range 4800).foldl (fun p tick =>
    let u := if finished p then p else step p 1
    match u with
    | some (some (q,i,j,t)) =>
      if tick%72=0 then
        let buf := (List.range 145).toArray.map t
        some (some (q,i,j,fun k => buf[k]?.getD false))
      else u
    | _ => u) initial
  let desired := encode (guardEnd want (1 : Fin 2) 1 expected)
  match p,desired with
  | some (some (p,i,j,t)),some (some (c,ii,jj,u)) =>
    finished (some (some (p,i,j,t))) && p==c && i==ii && j==jj &&
      (List.range 145).all (fun k => t k==u k)
  | _,_ => false

example : check 5 4 true=true := by native_decide
example : check 5 3 false=true := by native_decide
example : check 1 0 true=true := by native_decide
