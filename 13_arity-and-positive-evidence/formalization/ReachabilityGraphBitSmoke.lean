import P13.PhysicalCounting.ReachabilityGraphPayload

open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter

private def edge (p a : Fin 2) : Bool := decide (p=0 ∧ a=1)

-- One live edge, the dead sink, and a two-bit cell in little-endian order.
example : graphDfaDigit edge 1 0=false := by native_decide
example : graphDfaDigit edge 1 1=true := by native_decide
example : graphDfaDigit edge 1 2=true := by native_decide
example : graphDfaDigit edge 1 3=false := by native_decide
-- Final flags occupy their own suffix; the sink can never accept.
example : graphDfaDigit edge 1 12=false := by native_decide
example : graphDfaDigit edge 1 13=true := by native_decide
example : graphDfaDigit edge 1 14=false := by native_decide

#check @graph_dfa_encoding_exact
#check @graph_payload_bit_first
