import P11.TwoTrackArcAdvance
import P11.TwoTrackCommandLoop

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open Outgoing

private def A (back : Bool) (x y : Fin 2) : Bool :=
  (x.val==0 && y.val==1) || (back && x.val==1 && y.val==0)

private def tape (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let c := (p-2)%8
    let v : ℕ := if c=2 then 2 else if c=1 ∨ c=3 then 0 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def TestDriver : CommandLoop.Driver 2 advanceSize 1 2 where
  cmd _ := advance
  entry := 0
  returned _ p := if advanceExit p then some 0 else none
  branch p _ _ _ _ := if p=0 then .next 1 .stay .right else .accept

private def check (back : Bool) (firstVertex : ℕ) : Bool :=
  let M := compile (CommandLoop.program TestDriver)
  let inp := Wide.graphInput (A back) (1 : Fin 2) 0
  let s := encode (mapConfig (CommandLoop.pc (0 : Fin 2))
    (advanceStart (8 : Fin (Wide.graphSize (1 : Fin 2) 0+2)) 1 tape))
  let step := unboundedStep M inp
  let first := expand (Guess.script (Guess.chooseValue candidate firstVertex) 0 (2*(C*4)+2))
  let (p,ok,_) := (first++List.replicate 18000 0).foldl (fun (p,ok,tick) a =>
    let u := step p a
    let v := match u with
      | some (some (s,i,j,t)) =>
        if tick%64=0 then
          let buf := (List.range 70).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (v,ok && decide (workHead u≤69),tick+1)) (s,true,0)
  p.isNone && ok

example : check true 1=true := by native_decide
example : check false 1=false := by native_decide
example : check true 0=false := by native_decide
