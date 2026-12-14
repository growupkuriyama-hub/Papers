import P13.PhysicalCounting.FleischerJackBlankEmitter

open P11.Complexity.WorkTape.TwoTrack
open P13.Diagnostics P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns

private def d : Fin 1→Fin 0→Fin 1 := fun _ => Fin.elim0
private def f : Fin 1→Bool := fun _ => false

-- At the smallest source state count and zero alphabet size,
-- no payload field or read address requires a larger physical bank.
example :
    let N := (encodeDfaSource d 0 f).length
    let w := diagnosticRegisterWidth (Length.width N)
    N<2^w ∧ fjStates 1<2^w ∧ fjLabels 1 0<2^w ∧ fjBits 1 0<2^w ∧
    tableBitWidth 1<w ∧ fjWidth 1<w :=
  fj_workspace_bounds d 0 f
