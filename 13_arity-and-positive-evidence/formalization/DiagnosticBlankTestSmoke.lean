import P13.PhysicalCounting.DiagnosticFleischerJackInput

open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def table : Fin 3→Fin 1→Fin 3 := fun p _ => p
private def footer := tableFooterOf (by decide : 0<3) table

#guard tableBitWidth 1 == 1
#guard tableBitWidth 3 == 2
#guard footer.payload == [false,false,true,false,false,true]
#guard (encodeTableFooter footer).length == 15
#guard decodeTableFooter (encodeTableFooter footer) == some footer
#check @compiled_blank_footer_test
#check @short_blank_standard_table_test
#check @fleischer_jack_blank_test
