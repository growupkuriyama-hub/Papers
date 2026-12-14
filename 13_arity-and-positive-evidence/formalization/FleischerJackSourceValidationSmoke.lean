import P13.PhysicalCounting.FleischerJackSourceValidation

open P13.Diagnostics.Indexed.PhysicalAdapter
open DiagnosticColumns

-- One state, one self-loop, final start: one zero cell plus one true flag.
private def good : DfaSourceFields := ⟨⟨1,1,1,[false,true]⟩,0⟩

#guard (validateSourceFields (encodeSourceFields good)).isSome
-- The literal bytes are valid even though the start-index unary field is empty.
#guard (encodeSourceFields good) == [false,true,false,true,false,true,false,true,false]
-- Each malformed input violates a different field/record check.
#guard !(validateSourceFields (encodeSourceFields {good with start := 1})).isSome
#guard !(validateSourceFields (encodeSourceFields {good with table := {good.table with bits := 2}})).isSome
#guard !(validateSourceFields (encodeSourceFields {good with table := {good.table with payload := [false]}})).isSome
#guard !(validateSourceFields (encodeSourceFields {good with table := {good.table with payload := [true,true]}})).isSome
#guard !(validateSourceFields ((encodeSourceFields good).take 8)).isSome
