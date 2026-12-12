import P11.TwoTrackVertexRange

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def tape (n v p : ℕ) : Symbol :=
  if p=1 ∨ p=18 then Counter.marker
  else if 2≤p ∧ p<18 then
    let z := (p-2)%4
    let r := (p-2)/4
    Counter.payload ((if z=0 then n else if z=1 then v else if z=2 then 15 else 7).testBit r)
  else blank

private def caller (wanted : Bool) : Source 2 2 where
  initial := 0
  action p x _ a :=
    if (p.val==1)=wanted ∧ x=.bit true ∧ a=1 then .accept else .reject

private def check (n v : ℕ) (wanted : Bool) (a : Fin 2) : Bool :=
  let D := Wide.vertexDriver (0 : Fin 4) 1 2
  let M := compile (link (singleChoice (Wide.drive D) 2) (caller wanted)
    (Wide.nodeExit Wide.vertexStop) (fun pc => if Wide.vertexFlag (C:=4) pc then 1 else 0))
  let s := encode (mapConfig leftPC (Wide.driveStart D 0 (2 : Fin 5) 2 (tape n v)))
  let step := unboundedStep M (fun _ : Fin 3 => true)
  let (p,ok) := (List.range 560).foldl (fun (p,ok) tick =>
    let u := step p a
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%64=0 then
          let buf := (List.range 40).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u≤37))) (s,true)
  p.isNone && ok

example : check 7 6 true 1=true := by native_decide
example : check 7 7 false 1=true := by native_decide
example : check 7 8 false 1=true := by native_decide
example : check 0 0 true 1=false := by native_decide
example : check 7 6 true 0=false := by native_decide
