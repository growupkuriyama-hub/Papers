import P13.PhysicalCounting.DiagnosticFooterValidation
import P13.PhysicalCounting.DiagnosticShapeGate
import P13.PhysicalCounting.DiagnosticCellRange

open P13.Diagnostics.Indexed.PhysicalAdapter

private def valid : TableFooter := ⟨3,1,2,[false,false,true,false,false,true]⟩
-- Same length and dimensions, but the first cell represents 3, not a state of Fin 3.
private def badCell : TableFooter := ⟨3,1,2,[true,true,true,false,false,true]⟩
private def badShape : TableFooter := ⟨3,1,2,[false,false]⟩

#guard validateFooterTable (encodeTableFooter valid) == some valid
#guard decodeTableFooter (encodeTableFooter badCell) == some badCell
#guard validateFooterTable (encodeTableFooter badCell) == none
#guard validateFooterTable (encodeTableFooter badShape) == none
#guard validateFooterTable [true,true,true] == none
#guard inputBlock (footerInput badCell) 0 2 == 3
#guard inputBlock (footerInput valid) 4 2 == 2
#check @compiled_blank_shape_test
#check @physical_cell_range_first
