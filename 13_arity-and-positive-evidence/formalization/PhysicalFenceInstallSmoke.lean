import P13.PhysicalFenceInstall

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.SpaceFence
open TwoTrack.Counter (marker payload)

private def exampleTape (cells j : ℕ) : Symbol :=
  if j=0 ∨ j=cells+1 then marker
  else if j≤cells then payload (j%2=0)
  else blank

private def install (cells : ℕ) : Bool :=
  let x : Fin 0→Bool := Fin.elim0
  let tape := pack (exampleTape cells)
  let start : Config 8 0 := some (some (0,0,0,openTape tape))
  let endp := read (TwoTrack.step installFence x) start (List.replicate (4*cells+7) 0)
  match endp with
  | some (some (pc,i,j,u)) => pc=7 && i.val=0 && j=0 &&
      (List.range (2*cells+7)).all (fun p => u p=fenceTape (2*(1+cells)+1) tape p)
  | _ => false

#guard install 0
#guard install 2
#guard install 5
#check @install_packed_bank_fence
