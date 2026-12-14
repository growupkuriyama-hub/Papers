import P13.PhysicalCounting.DiagnosticStandardMachine

open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def emptyDfa : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
private def noFinal : Fin 1→Bool := fun _ => false
private def encoded : TableFooter := tableFooterOf (by decide) (FleischerJack.table emptyDfa 0 noFinal)

example : Reach (unboundedStep standardDiagnosticMachine (footerInput encoded))
    (unboundedStart standardDiagnosticMachine) none := by
  apply (standard_diagnostic_fleischer_jack emptyDfa 0 noFinal rfl).mpr
  rintro ⟨_,h⟩
  cases h

example : ¬Reach (unboundedStep standardDiagnosticMachine (listInput []))
    (unboundedStart standardDiagnosticMachine) none := by
  intro h
  have ha := (standard_diagnostic_iff_capped _).mp h
  exact validated_footer_rejects_missing_separators _ (by
    rintro ⟨i,_,_,_⟩; exact Fin.elim0 i) ha

#check @standard_diagnostic_all_branches
#check @standard_diagnostic_delayed_fleischer_jack
