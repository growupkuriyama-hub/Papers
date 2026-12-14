import P13.PhysicalFooterWriter

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker payload)

private def fields123 := footerWriter (0:Fin 4) 1 2 3

private def prepared (u v w p : ℕ) : Symbol :=
  if p=0 ∨ p=13 then marker
  else if p≤12 then
    let column := (p-1)%4
    payload ((if column=1 then u else if column=2 then v else if column=3 then w else 0).testBit ((p-1)/4))
  else blank

private def bits (u v w : ℕ) : List Bool :=
  let x : Fin 0→Bool := Fin.elim0
  let W := compileWriter fields123
  let s : Config _ 0 := some (some (fields123.machine.initial,0,1,prepared u v w))
  emission (unboundedStep W.machine x) (W.outputAt x) (encode s) (List.replicate 3200 0)

-- The first field is 2, the second is zero, the third is 3.
-- No extra bit is emitted at either physical switch.
#guard bits 2 0 3 == [false,true,true,false,false,true,true,true]

#guard bits 0 0 0 == [false,false,false]
#guard bits 1 2 1 == [false,true,false,true,true,false,true]
