import P13.PhysicalOpenGuest
import P13.PhysicalForcedPrefix

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.SpaceFence

private def allocate : Source 2 1 :=
  ⟨0,fun p _ b _ => if p=0 then .next 1 (true,true) .stay .right else .next 1 b .stay .stay⟩
private def returned (p : Fin 2) : Bool := p=1

private def advance (n : ℕ) : Config (controlSize 2) 0 :=
  read (TwoTrack.step (guest (compile allocate)) Fin.elim0) (initial (guest (compile allocate)))
    (List.replicate n 0)

#guard !(atExit (alignedExit returned) (advance 1))
#guard !(atExit (alignedExit returned) (advance 2))
#guard !(atExit (alignedExit returned) (advance 3))
#guard atExit (alignedExit returned) (advance 4)
#check @open_compiled_first_exit
#check @link_deterministic_all_traces
