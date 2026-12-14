import P13.PhysicalCounting.DiagnosticGuardedTest

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def badShape : TableFooter := ⟨1,1,1,[]⟩

-- A fully delimited footer can be malformed. Its actual guarded
-- diagnostic rejects, not just the stand-alone shape procedure.
example : ¬ Accepts guardedFooterMachine (footerInput badShape)
    (preparedCap (encodeTableFooter badShape).length) :=
  guarded_footer_rejects_bad_length badShape (by decide)

#check @guarded_footer_canonical_test
