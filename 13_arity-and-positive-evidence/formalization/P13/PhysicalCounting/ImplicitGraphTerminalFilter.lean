import P13.PhysicalCounting.ImplicitGraphGuards

/-! Reserved accepting and rejecting configurations only have
stuttering successors. The clock guard already handles stuttering,
so a non-idle terminal source never needs the live instruction
simulation, even when there are no available choices. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

theorem packed_terminal_no_nonidle {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool)
    (p z : Fin (P11.Complexity.WorkTape.size q N k)) (h : p.val<2) (hne : p≠z) :
    packedArcBit M x p z=false := by
  apply Bool.eq_false_of_not_eq_true
  intro hArc
  obtain ⟨a,ha⟩ := (packedArcBit_iff M x p z).mp hArc
  apply hne
  rw [←ha]
  have hp : p.val=0 ∨ p.val=1 := by omega
  rcases hp with hp|hp
  · have he : p=(packedCodec q N k).symm none := by
      rw [rank_reencode_accepting]
      exact Fin.ext hp
    rw [he]
    simp [packedOrdinalStep,packedStep]
  · have he : p=(packedCodec q N k).symm (some none) := by
      rw [rank_reencode_rejecting]
      exact Fin.ext hp
    rw [he]
    simp [packedOrdinalStep,packedStep]

def activeSourceSelector : GuardTree 128 Bool :=
  .node [(implicitSourceState,initZero,false),(implicitSourceState,fjDivOneCol,false)] (.leaf true) (.leaf false)

def activeSourceJob (Q : AlignedRoutine) (active : Bool) : AlignedRoutine :=
  if active then Q else constantGraphQuery false

def activeSourceFilter (Q : AlignedRoutine) :=
  activeSourceSelector.calls initZero (activeSourceJob Q)

theorem active_source_first {q c N k : ℕ} {K : Fin 128→Prop} (M : Program q c) (x : Fin N→Bool)
    (p z : Fin (P11.Complexity.WorkTape.size q N k)) (hne : p≠z)
    (Q : AlignedRoutine) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hp : bankNumbers ws implicitSourceState=p.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hK : ∀ j,K j→GraphCellStable j)
    (hActive : 2≤p.val → ImplicitBitResult Q x i b t ws (packedArcBit M x p z) K) :
    ImplicitBitResult (activeSourceFilter Q) x i b t ws (packedArcBit M x p z) K := by
  apply implicit_guard_first activeSourceSelector (activeSourceJob Q) _ x i b t ws hL hRows hR
  by_cases h : 2≤p.val
  · have hZ : p.val≠0 := by omega
    have hO : p.val≠1 := by omega
    have hv : ∀ k,value (column k ws)=bankNumbers ws k := fun _ => rfl
    simpa [activeSourceSelector,GuardTree.select,registerTest,hv,h0,h1,hp,hZ,hO,activeSourceJob] using hActive h
  · have ht : p.val=0 ∨ p.val=1 := by omega
    have hArc := packed_terminal_no_nonidle M x p z (by omega) hne
    rw [hArc]
    have hv : ∀ k,value (column k ws)=bankNumbers ws k := fun _ => rfl
    have const := (implicit_constant_first false x i b t ws h0 h1 hL hRows hR).weaken hK
    rcases ht with ht|ht <;>
      simpa [activeSourceSelector,GuardTree.select,registerTest,hv,h0,h1,hp,ht,activeSourceJob] using const

end P13.Diagnostics.ReachabilityDFA
