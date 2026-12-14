import P13.PhysicalUnaryWriter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker payload)

private def prepared (n p : ℕ) : Symbol :=
  if p=0 ∨ p=7 then marker
  else if p≤6 then payload ((p-1)%2=1 && n.testBit ((p-1)/2))
  else blank

private def bits (n : ℕ) : List Bool :=
  let input : Fin 0→Bool := Fin.elim0
  let W := compileWriter (unaryWriter (0:Fin 2) 1)
  let cfg := encode (driveStart (unaryOutputDriver (0:Fin 2) 1) 0 0 1 (prepared n))
  emission (unboundedStep W.machine input) (W.outputAt input) cfg (List.replicate 1200 0)

#guard bits 0 == [false]
#guard bits 2 == [false,true,true]
#guard bits 7 == [false,true,true,true,true,true,true,true]
