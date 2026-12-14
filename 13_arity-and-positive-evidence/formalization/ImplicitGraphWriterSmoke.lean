import P13.PhysicalCounting.ImplicitGraphWriter

open P11.Complexity.WorkTape P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter

private def source : Program 1 1 := ⟨0,fun _ _ _ _ => .accept⟩
private def emptyInput (i : Fin 0) : Bool := Fin.elim0 i

-- The whole prepared word and its footer come from an actual blank
-- source execution, not from providing the graph as an input tape.
-- This instantiates the universal circuit theorem rather than
-- simulating the very long expanded DFA output.
example :
    let Q := implicitPhysicalGraphQuery source (by decide)
    let e := dagEdge (k:=logarithmicCut 0 0 0) source emptyInput
    BootGraphResult (blankImplicitBank 0 0 0) (blankImplicitExit 0 0 0)
      (implicitHeaderArity 1 0 0 0) (queryPreparedGraphPayload Q) (queryPreparedGraphPayloadExit Q)
      emptyInput diagnosticOrigin (implicitAllocWidth 0 0 0 0)
      (encodeDfaSource (step e) (live (dagFirst source)) (final (dagLast 1 0 (logarithmicCut 0 0 0)))) :=
  implicit_blank_writer_first source emptyInput (by decide) 0 0 0 (by decide)

example : implicitStateCount≠(126 : Fin 128) := by decide
example : FjBitStable implicitStateCount := by decide

#check @implicit_graph_payload_bit_first
#check @implicit_prepared_graph_writer_first
#check @nonacceptance_to_dfa_emptiness
#check @proposition_9_2_of_virtual_input
