import P13.PhysicalBitWriter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.WriteOnlyOutput TwoTrack.Wide
open TwoTrack.Counter (marker payload)

private def cols : Fin 8↪Fin 8 := Function.Embedding.refl _
private def prepared (n j p : ℕ) : Symbol :=
  if p=0 ∨ p=33 then marker
  else if p≤32 then
    let col := (p-1)%8
    let row := (p-1)/8
    payload ((if col=1 then j else if col=2 ∨ col=6 then 1
      else if col=3 ∨ col=7 then n else 0).testBit row)
  else blank

private def bits (n j : ℕ) : List Bool :=
  let input : Fin 0→Bool := Fin.elim0
  let W := compileWriter (writeWideBit cols)
  let cfg := encode (mapConfig leftPC (wideBitStart cols 0 0 (prepared n j)) : Config (WideBitSize cols+3) 0)
  emission (unboundedStep W.machine input) (W.outputAt input) cfg (List.replicate 6500 0)

#guard bits 3 0 == [true]
#guard bits 3 2 == [false]
#guard bits 2 1 == [true]
#check @physical_write_work_bit_first
