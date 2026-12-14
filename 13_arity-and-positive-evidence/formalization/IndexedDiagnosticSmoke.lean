import P13.IndexedDiagnosticMembership
import P13.CompletionActualCovers
import P13.ShortWidthForestCut

open P11.Complexity.IndexedMachine
open P13.Diagnostics.Indexed

private def oneBranch : Code Bool Bool Unit
  | false,true => some (.inl true)
  | true,true => some (.inr ())
  | _,_ => none

#guard replay oneBranch [true,true] false == some ()
#guard replay oneBranch [true,false] false == none
#guard (number (Bool × (Fin 3 ⊕ Unit)) (true,.inr ())).val == 7
#guard (number (Bool × (Fin 3 ⊕ Unit))).symm ⟨7, by decide⟩ == (true,.inr ())

#check @tableFor_exact
#check @positiveTable_exact
#check @streamedCell_exact
#check @positive_emitter_registers
#check @dagMembership_exact
#check @dagMembership_short
#check @dagMembership_registers
#check @P13.Completion.records_and_covers
#check @P13.OneHole.ForestCut.safe_width_of_forest_height
