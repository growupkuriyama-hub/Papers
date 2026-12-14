import P13.Proposition92Core

open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.TransitionTape DiagnosticColumns

example : ¬RawPositiveTyping malformedFallbackBits := by
  intro h
  exact malformed_fallback_target_rejects ((standard_diagnostic_exact _).mpr h)

private def d : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
private def noFinal : Fin 1→Bool := fun _ => false
private def tableBits := encodeTableFooter (tableFooterOf (by decide : 0<fjStates 1)
  (FleischerJack.table d 0 noFinal))

example : RawPositiveTyping tableBits := by
  apply (standard_diagnostic_exact _).mp
  apply (standard_diagnostic_fj_nonempty_alphabet d 0 noFinal (by decide)).mpr
  rintro ⟨_,hf⟩
  cases hf

example : FixedLogspaceTransducer RawEmptyDfa RawPositiveTyping :=
  raw_dfa_emptiness_reduces_to_positive_typing
