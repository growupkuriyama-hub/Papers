import P13.PhysicalCounting.CountingFixedPrepared

open P13.Diagnostics.Indexed.PhysicalAdapter

#guard countingLayerDecision 0 0 == some (.inl 7)
#guard countingLayerDecision 0 1 == some (.inl 1)
#guard countingLayerDecision 3 1 == none
#guard countingLayerDecision 4 1 == none
#guard countingLayerDecision 6 0 == some (.inl 0)
#guard countingLayerDecision 11 1 == some (.inl 12)
#guard countingLayerDecision 12 0 == some (.inr ())
#guard countingLayerDecision 12 1 == none

-- The register allocation does not alias the two endpoint
-- codes, prior and next counts, or the depth and its fuel.
#guard DiagnosticColumns.initialColumn 1 1 1 62 == 1
#guard DiagnosticColumns.initialColumn 1 1 1 71 == 0
#guard DiagnosticColumns.initialColumn 1 1 1 66 == 1
#guard DiagnosticColumns.initialColumn 1 1 1 69 == 0
#guard DiagnosticColumns.initialColumn 1 1 1 63 == 0
#guard DiagnosticColumns.initialColumn 1 1 1 70 == 4
