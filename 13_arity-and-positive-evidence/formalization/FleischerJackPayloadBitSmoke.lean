import P13.PhysicalCounting.FleischerJackPayloadBit

open P13.Diagnostics P13.Diagnostics.Indexed.PhysicalAdapter

-- Prepare a new bit without changing the source arithmetic, payload
-- ordinal, computed cell value or footer fields.
#guard copyOrigin fjPayloadCopies fjBitRemainderCol == fjOutputOrdinal
#guard copyOrigin fjEmitCopies (fjEmitSelect 1) == fjBitRemainderCol
#guard copyOrigin fjEmitCopies (fjEmitSelect 3) == fjCellColumn
#guard copyOrigin fjEmitCopies (fjEmitSelect 7) == fjCellColumn
example : FjPayloadStable fjOutputOrdinal := by decide
example : FjPayloadStable fjFooterStates := by decide
example : FjPayloadStable fjFooterLabels := by decide
example : FjPayloadStable fjOutWidthCol := by decide
