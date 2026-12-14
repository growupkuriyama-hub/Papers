import P13.PhysicalCounting.ReachabilityGraphWriter

open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter

private def edge (p a : Fin 2) : Bool := decide (p=0 ∧ a=1)

-- The last bit of the transition block is followed immediately by
-- all three final flags. The dead sink has a false final flag.
example : ((fjPayloadTail (graphDfaDigit edge 1) 0 12) ++
    fjPayloadTail (graphDfaDigit edge 1) 12 3).drop 11 = [true,false,true,false] := by
  native_decide

example : ((fjPayloadTail (graphDfaDigit edge 1) 0 12) ++
    fjPayloadTail (graphDfaDigit edge 1) 12 3).length=15 := by
  native_decide

#check @graph_standard_writer_on_canonical
