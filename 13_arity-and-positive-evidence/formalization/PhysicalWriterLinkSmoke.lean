import P13.PhysicalWriterLink
import P13.PhysicalUnaryWriter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker payload)

private def f1 := unaryWriter (0:Fin 4) 1
private def f2 := unaryWriter (0:Fin 4) 2
private def f3 := unaryWriter (0:Fin 4) 3
private def fields12 := linkWriter f1 f2 (nodeExit unaryOutputStop) (fun _ => f2.machine.initial)
private def fields123 := linkWriter fields12 f3
  (secondExit (nodeExit unaryOutputStop)) (fun _ => f3.machine.initial)

private def prepared (p : ℕ) : Symbol :=
  if p=0 ∨ p=13 then marker
  else if p≤12 then
    let column := (p-1)%4
    payload ((if column=1 then (2:ℕ) else if column=3 then 3 else 0).testBit ((p-1)/4))
  else blank

private def bits : List Bool :=
  let x : Fin 0→Bool := Fin.elim0
  let W := compileWriter fields123
  let s : Config _ 0 := some (some (fields123.machine.initial,0,1,prepared))
  emission (unboundedStep W.machine x) (W.outputAt x) (encode s) (List.replicate 3200 0)

-- The first field is 2, the second is zero, the third is 3.
-- No extra bit is emitted at either physical switch.
#guard bits == [false,true,true,false,false,true,true,true]
