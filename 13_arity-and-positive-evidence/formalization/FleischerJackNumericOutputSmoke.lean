import P13.PhysicalCounting.FleischerJackNumericOutput

open P13.Diagnostics
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

-- n=2, m=1: live codes are 1,2,3,4. The first two labels
-- are the advancing layer labels; 2 and 3 are reset aliases.
#guard FleischerJack.numericJob 2 1 0 2 == .dead
#guard FleischerJack.numericJob 2 1 1 0 == .advance 0 0 1
#guard FleischerJack.numericJob 2 1 1 1 == .dead
#guard FleischerJack.numericJob 2 1 2 1 == .dead
#guard FleischerJack.numericJob 2 1 4 2 == .reset 1
#guard FleischerJack.numericJob 2 1 4 3 == .reset 1

private def d : Fin 2→Fin 1→Fin 2 := fun p _ => if p=0 then 1 else 0
private def f : Fin 2→Bool := fun p => p=1
#guard fjNumericEncoding 2 1 0 (FleischerJack.numericStep d) (FleischerJack.numericFinal f) ==
    encodeTableFooter (tableFooterOf (by decide) (FleischerJack.table d 0 f))
#check @fj_output_address_envelope
