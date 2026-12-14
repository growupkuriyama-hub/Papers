import P13.PhysicalCounting.DiagnosticFleischerJackInput

open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.FleischerJack

private def d : Fin 2→Fin 1→Fin 2 := fun _ _ => 1
private def final : Fin 2→Bool := fun p => decide (p=0)

#guard (List.finRange 5).all (fun p => (List.finRange 4).all (fun a =>
  emitAt d 0 final (finProdFinEquiv (p,a))==table d 0 final p a))
#guard !(delayedFinal final (delayedStart 2))
#guard delayedFinal final (read (delayedTable d 0) (delayedStart 2) [0])
#guard delayedFinal final (read (delayedTable d 0) (delayedStart 2) [0,(finSuccEquiv 1).symm none])
#guard !(delayedFinal final (read (delayedTable d 0) (delayedStart 2) [0,(finSuccEquiv 1).symm (some 0)]))
#check @P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns.bounded_canonical_table_test
