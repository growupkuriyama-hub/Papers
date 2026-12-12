import P11.TwoTrackOutgoingEdge

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack

private def A (edge : Bool) (p q : Fin 2) : Bool := edge && p.val==1 && q.val==0

private def tape (row p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let v := if col=2 then 2 else if col=3 then row else if col=1 then 0 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (row : Fin 2) (edge : Bool) (a : Fin 2) : Bool :=
  let D := Outgoing.D
  let M := compile (CommandLoop.program D)
  let input := Wide.graphInput (A edge) (1 : Fin 2) 0
  let s := encode (mapConfig (CommandLoop.pc (0 : Fin 3))
    (Outgoing.entry 0 (8 : Fin (Wide.graphSize (1 : Fin 2) 0+2)) 2 (tape row.val)))
  let step := unboundedStep M input
  let (p,ok) := (List.range 7200).foldl (fun (p,ok) tick =>
    let u := step p a
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%64=0 then
          let buf := (List.range 70).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u≤69))) (s,true)
  p.isNone && ok

example : check 1 true 0=true := by native_decide
example : check 0 true 0=false := by native_decide
example : check 1 false 0=false := by native_decide
example : check 1 true 1=false := by native_decide
