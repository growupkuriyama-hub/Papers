import P13.PhysicalCounting.ReachabilityGraphQueryFooter

open P13.Diagnostics.ReachabilityDFA P13.Diagnostics.Indexed.PhysicalAdapter

-- The typed empty physical tape is not a canonical encoding of a
-- graph. Still, both actual protected constant readers satisfy the
-- alternate input contract for the singleton graph with no edges.
example (mode : DfaRecord) :
    GraphQueryContract (constantGraphQuery (match mode with | .transition => false | .finalFlag => true))
      (fun i : Fin 0 => Fin.elim0 i) mode (fun (_ _ : Fin 1) => false) (0 : Fin 1) :=
  singleton_graph_query_contract (fun i => Fin.elim0 i) mode

example :
    queryPreparedGraphPayload graphQuery=preparedGraphPayload :=
  query_prepared_graph_specializes

#check @query_prepared_graph_payload_contract

open P11.Complexity.WorkTape.TwoTrack

private def singletonReader (mode : DfaRecord) : AlignedRoutine :=
  constantGraphQuery (match mode with | .transition => false | .finalFlag => true)

-- Once the bank is prepared, the actual two-mode payload and footer
-- writer can run on an empty input rather than a graph encoding.
example (b width : ℕ) (t : ℕ→Symbol) (hw : graphDfaWidth 1<width)
    (hFrame : StableGraphFrame b width 1 0 0 t) :
    GraphFooterResult (queryPreparedGraphPayload singletonReader) (fun i : Fin 0 => Fin.elim0 i)
      (queryPreparedGraphPayloadExit singletonReader) b width t
      (encodeDfaSource (step (fun (_ _ : Fin 1) => false)) (live (0 : Fin 1)) (final (0 : Fin 1))) :=
  query_prepared_graph_writer_contract (fun (_ _ : Fin 1) => false) singletonReader
    (fun i : Fin 0 => Fin.elim0 i) 0 0 (singleton_graph_query_contract _) b width t hw (by positivity) hFrame
