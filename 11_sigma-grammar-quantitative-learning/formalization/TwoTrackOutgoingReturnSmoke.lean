import P11.TwoTrackOutgoingReturn

open P11.Complexity.WorkTape
open P11.Complexity.WorkTape.TwoTrack
open Outgoing

private def A (x y : Fin 2) : Bool := x.val==0 && y.val==1

private def tape (p : ℕ) : Symbol :=
  if p=1 ∨ p=34 then Counter.marker
  else if 2≤p ∧ p<34 then
    let col := (p-2)%8
    let v : ℕ := if col=2 then 2 else if col=3 ∨ col=1 then 0 else 3
    Counter.payload (v.testBit ((p-2)/8))
  else blank

private def check (v : ℕ) (col : Fin 2) : Bool :=
  let bs : Fin (Wide.graphSize (1 : Fin 2) 0+2) := 9
  let M := compile edgeReturnBlock.source
  let inp := Wide.graphInput A (1 : Fin 2) 0
  let start := encode (mapConfig leftPC (mapConfig (CommandLoop.pc (0 : Fin 3)) (entry 0 bs 2 tape)))
  let step := unboundedStep M inp
  let first := expand (Guess.script (Guess.chooseValue candidate v) 0 (2*(C*4)+2))
  let choices := first++List.replicate 7000 0
  let (p,ok,_) := choices.foldl (fun (p,ok,tick) a =>
    let u := step p a
    let r := match u with
      | some (some (s,i,j,t)) =>
        if tick%64=0 then
          let buf := (List.range 70).toArray.map t
          some (some (s,i,j,fun k => buf[k]?.getD false))
        else u
      | _ => u
    (r,ok && decide (workHead u≤69),tick+1)) (start,true,0)
  match p with
  | some (some (state,i,j,t)) =>
    ok && decide (state=(phaseCodec (3*Q+1)).symm (.inl AcceptReturn.returnPC)) &&
      i.val==(Wide.graphDataAt (1 : Fin 2) 0 0 col).val && j==2 &&
      (List.range 4).all (fun r => t (2*(2+C*r+candidate.val)+1)==col.val.testBit r)
  | _ => false

example : check 1 1=true := by native_decide
example : check 1 0=false := by native_decide
example : check 0 0=false := by native_decide
example : check 3 1=false := by native_decide
