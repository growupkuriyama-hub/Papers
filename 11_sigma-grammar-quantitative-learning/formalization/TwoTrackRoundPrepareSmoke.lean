import P11.TwoTrackRoundPrepare

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged

private def lane (odd reset : Bool) (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let j := (p-2)%8
    let v : ℕ :=
      if odd then
        if j=2 then (if reset then 5 else 11)
        else if j=3 ∨ j=4 then (if reset then 0 else 7)
        else 13
      else if j=1 then 0 else if j=2 then 5 else 8
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (a : Fin 2) : Bool :=
  let M := compile roundPrep
  let step := unboundedStep M (Fin.elim0 (α:=Bool))
  let before := PreservedStride.weave (lane false false) (lane true false)
  let expected := PreservedStride.weave (lane false false) (lane true true)
  let initial := encode (roundPrepStart (1 : Fin 2) 1 before)
  let done u :=
    match u with
    | some (some (p,_,_,_)) =>
      match phaseCodec _ p with
      | .inl q => roundPrepExit q
      | _ => false
    | _ => false
  let p := (List.range 5000).foldl (fun p tick =>
    let u := if done p then p else step p a
    match u with
    | some (some (q,i,j,t)) =>
      if tick%72=0 then
        let buf := (List.range 142).toArray.map t
        some (some (q,i,j,fun k => buf[k]?.getD false))
      else u
    | _ => u) initial
  match p with
  | some (some (_,i,j,t)) =>
    done p && i==1 && j==8 && (List.range 142).all (fun k => t k==pack expected k)
  | _ => false

example : check 0=true := by native_decide
example : check 1=true := by native_decide
