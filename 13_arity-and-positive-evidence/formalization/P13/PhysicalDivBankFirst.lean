import P13.PhysicalEmbeddedArithmetic

/-! A callable physical division on arbitrary selected columns.
Restoring the caller's bank format is part of the bounded
first-exit contract, including both bank delimiters. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

theorem bank_division_first {C n : ℕ} (select : Fin 5↪Fin C) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hD : 0<value (column (select 0) ws)) (hOne : value (column (select 4) ws)=1)
    (hFit : value (column (select 3) ws)+value (column (select 1) ws)/value (column (select 0) ws)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := liftDriver select divDriver
    let a := value (column (select 1) ws)
    let d := value (column (select 0) ws)
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤(4*(a/d)+2)*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) x (nodeExit divDone) (driveStart D 0 i (b+1) t) as
        (driveStart D 4 i (b+1) u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column (select 1) out)=a%d ∧
      value (column (select 3) out)=value (column (select 3) ws)+a/d ∧
      column (select 0) out=column (select 0) ws ∧
      column (select 4) out=column (select 4) ws ∧
      (∀ p,p∉Set.range select → column p out=column p ws) ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  obtain ⟨out,hRun,hRem,hQuot,hKeep,hKeepOne,hOutside⟩ :=
    division_until_embedded select x i ws hD hOne hFit
  obtain ⟨as,u,hTime,hSpace,hExit,hRows,hFrame⟩ := hRun.replay b t hl hw hr
  rw [List.length_replicate] at hTime
  change (∀ p,p≤b ∨ b+C*ws.length<p → u p=t p) at hFrame
  exact ⟨as,u,out,hTime,hSpace,hExit,hRows,hRun.live.width,hRem,hQuot,hKeep,hKeepOne,hOutside,
    (hFrame b (.inl le_rfl)).trans hl,(hFrame _ (.inr (by omega))).trans hr⟩

theorem column_value_fits {C : ℕ} (p : Fin C) (ws : List (Row C)) :
    value (column p ws)<2^ws.length := by
  simpa only [column,List.length_map] using TwoTrack.Counter.value_lt (column p ws)

end P13.Diagnostics.Indexed.PhysicalAdapter
