import P13.PhysicalCounting.SurveyArithmetic

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker payload)
open TwoTrack.CommandLoop

namespace SurveyArithmeticRegression

private def x : Fin 1→Bool := fun _ => false

private def fixture (count q : ℕ) : Symbol :=
  if q=0 ∨ q=13 then marker
  else if q<13 then
    let k := (q-1)%4
    let v := if k=1 then count else if k=2 then 5 else if k=3 then 7 else 0
    payload (v.testBit ((q-1)/4))
  else blank

private def readCol (t : ℕ→Symbol) (k : ℕ) : ℕ :=
  value ((List.range 3).map (fun r => (t (1+4*r+k)).2))

private def run (B : Block 2 2) (cfg : Config B.controls 1) (fuel : ℕ) :
    Option (ℕ×ℕ×ℕ×ℕ) :=
  match cfg,fuel with
  | some (some (p,i,j,t)),k+1 =>
    match B.returned p with
    | some f => if i.val==0 && j==0 then some (f.val,readCol t 1,readCol t 2,readCol t 3) else none
    | none => run B (TwoTrack.step B.source x cfg 0) k
  | _,_ => none

private def trial (op : Wide.Command 4) (count : ℕ) : Option (ℕ×ℕ×ℕ×ℕ) :=
  let B := arithmeticBlock op
  run B (blockAt B.source 0 (fixture count)) 100

#guard trial (increaseCommand 0 1) 2 == some (0,3,5,7)
#guard trial (decreaseCommand 0 1) 2 == some (0,1,5,7)
#guard trial (increaseCommand 0 1) 7 == some (1,0,5,7)
#guard trial (decreaseCommand 0 1) 0 == some (1,7,5,7)

end SurveyArithmeticRegression
