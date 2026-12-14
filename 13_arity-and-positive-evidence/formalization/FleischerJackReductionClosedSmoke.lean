import P13.PhysicalCounting.FleischerJackReductionClosed

open P11.FixedTyping.LabelledGraph
open P13.Diagnostics

private def d : Fin 1→Fin 1→Fin 1 := fun _ _ => 0

-- A final start gives an internal branch without adding any state.
example : ¬TableCondition (FleischerJack.table d 0 (fun _ => true)) := by
  intro h
  have hEmpty := (FleischerJack.table_condition_iff_empty_nonempty_alphabet d 0
    (fun _ => true) (by decide)).mp h
  exact hEmpty ⟨[],rfl⟩

example : TableCondition (FleischerJack.table d 0 (fun _ => false)) :=
  (FleischerJack.table_condition_iff_empty_nonempty_alphabet d 0 (fun _ => false)
    (by decide)).mpr (by rintro ⟨w,h⟩; contradiction)
