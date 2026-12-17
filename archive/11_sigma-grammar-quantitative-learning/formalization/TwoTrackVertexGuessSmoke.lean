import P11.TwoTrackVertexGuess

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def width : ℕ := 3
private def tape (n p : ℕ) : Symbol :=
  if p=1 ∨ p=2+4*width then Counter.marker
  else if 2≤p ∧ p<2+4*width then
    let col := (p-2)%4
    let row := (p-2)/4
    Counter.payload ((if col=0 then n else if col=1 then 7 else if col=2 then 5 else 2).testBit row)
  else blank

private def verify (n expected : ℕ) (any : Bool) : Source (4*width+1) 2 where
  initial := 0
  action p _ x a :=
    if p.val=4*width then
      if x=Counter.marker ∧ a=1 then .accept else .reject
    else
      let col := p.val%4
      let row := p.val/4
      let v := if col=0 then n else if col=1 then expected
        else if col=2 then (expected+8-n)%8 else 2
      if x=Counter.payload (v.testBit row) ∨ any then .next (p+1) x .stay .right else .reject

private def check (n candidate expected : ℕ) (any : Bool) (callerChoice : Fin 2) : Bool :=
  let dst : Fin 4 := 1
  let M := compile (Guess.vertexGuess (0 : Fin 4) dst 2 (verify n expected any) 0)
  let s := encode (mapConfig leftPC (Guess.active (Guess.ready dst) (1 : Fin 4) 2 (tape n)))
  let step := unboundedStep M (fun _ : Fin 2 => true)
  let first := expand (Guess.script (Guess.chooseValue dst candidate) 0 (2*(4*width)+2))
  let choices := first ++ List.replicate 800 callerChoice
  let (p,ok,_) := choices.foldl (fun (p,ok,tick) a =>
    let u := step p a
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%64=0 then
          let buf := (List.range 40).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u≤29),tick+1)) (s,true,0)
  p.isNone && ok

example : check 5 4 4 false 1=true := by native_decide
example : check 5 0 0 false 1=true := by native_decide
example : check 5 5 5 true 1=false := by native_decide
example : check 5 7 7 true 1=false := by native_decide
example : check 0 0 0 true 1=false := by native_decide
example : check 5 4 1 false 1=false := by native_decide
example : check 5 4 4 false 0=false := by native_decide
