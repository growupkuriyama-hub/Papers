import P13.PhysicalCounting.FleischerJackSourceRead

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack

private theorem width2 : tableBitWidth 2=1 :=
  max_eq_left (Length.width_min (show 1<(2:ℕ)^1 by decide))

private def d : Fin 2→Fin 1→Fin 2 := fun p _ => if p=0 then 1 else 0
private def f : Fin 2→Bool := fun p => p=1

-- Two distinct transitions and two different final flags on the
-- same input, followed by the four declared source fields.
#guard encodeDfaSource d 0 f ==
  [true,false,false,true,false,true,true,false,true,false,true,false]

example : DensePrefix (dfaSourceInput d 0 f) (tableBitWidth 2) d := dfa_transition_prefix d 0 f
example :
    readInput (dfaSourceInput d 0 f)
      (⟨3,by rw [dfa_source_length,width2]; decide⟩ : Fin ((encodeDfaSource d 0 f).length+2))=.bit false := by
  obtain ⟨_,h⟩ := dfa_final_cell d 0 f (0 : Fin 2)
  simpa only [width2,Nat.mul_one,Fin.val_zero,Fin.val_one] using h
example :
    readInput (dfaSourceInput d 0 f)
      (⟨4,by rw [dfa_source_length,width2]; decide⟩ : Fin ((encodeDfaSource d 0 f).length+2))=.bit true := by
  obtain ⟨_,h⟩ := dfa_final_cell d 0 f (1 : Fin 2)
  simpa only [width2,Nat.mul_one,Fin.val_zero,Fin.val_one] using h
#check @dfa_transition_physical_read
#check @dfa_final_physical_read
