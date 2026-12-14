import P13.PhysicalCounting.ReachabilityGraphRead

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.ReachabilityDFA

private def e (p a : Fin 2) : Bool := decide (p=0 ∧ a=1)

#guard (encodeGraph e 0 1).length == 15
#guard parseSourceFields (encodeGraph e 0 1) == some (graphFields e 0 1)

-- A present edge, an absent reverse edge, and the actual final flag.
example : readInput (listInput (encodeGraph e 0 1)) 2 = .bit true :=
  graph_record_bit .transition e 0 1 0 1
example : readInput (listInput (encodeGraph e 0 1)) 3 = .bit false :=
  graph_record_bit .transition e 0 1 1 0
example : readInput (listInput (encodeGraph e 0 1)) 6 = .bit true :=
  graph_record_bit .finalFlag e 0 1 1 0
