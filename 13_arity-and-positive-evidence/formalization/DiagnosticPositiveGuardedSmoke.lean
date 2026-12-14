import P13.PhysicalCounting.DiagnosticPositiveGuardedTest

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def zeroStates : TableFooter := ⟨0,2,1,[]⟩
private def zeroLetters : TableFooter := ⟨2,0,1,[]⟩
private def zeroWidth : TableFooter := ⟨2,1,0,[]⟩

-- The shape identity holds in all three examples. The new part of
-- the whole program rejects them even though the shape gate passes.
example : ¬ Accepts positiveGuardedFooterMachine (footerInput zeroStates)
    (preparedCap (encodeTableFooter zeroStates).length) :=
  positive_guarded_rejects_zero_dimension zeroStates (.inl rfl)
example : ¬ Accepts positiveGuardedFooterMachine (footerInput zeroLetters)
    (preparedCap (encodeTableFooter zeroLetters).length) :=
  positive_guarded_rejects_zero_dimension zeroLetters (.inr (.inl rfl))
example : ¬ Accepts positiveGuardedFooterMachine (footerInput zeroWidth)
    (preparedCap (encodeTableFooter zeroWidth).length) :=
  positive_guarded_rejects_zero_dimension zeroWidth (.inr (.inr rfl))
#check @positive_guarded_canonical_test
