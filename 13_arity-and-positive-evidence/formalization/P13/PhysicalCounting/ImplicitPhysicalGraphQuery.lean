import P13.PhysicalCounting.ImplicitActiveRecord
import P13.PhysicalCounting.ImplicitGraphTerminalFilter

/-! Full physical graph-record reader for a prepared implicit
configuration bank. It needs neither a literal graph tape nor a
local-edge callback. All the writer's persistent high registers
outside its existing query scratch survive the call. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def ImplicitWriterStable (j : Fin 128) : Prop := GraphCellStable j ∧ 44≤j.val

def implicitPhysicalGraphQuery {q c : ℕ} (M : Program q c) (hq : 0<q) : DfaRecord→AlignedRoutine
  | .transition => implicitTransition (activeSourceFilter (activeRecordCompare M hq))
  | .finalFlag => implicitFinal

private theorem packed_active_representation {q N k : ℕ}
    (p : Fin (P11.Complexity.WorkTape.size q N k)) (hp : 2≤p.val) :
    ∃ (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1))), p=activeRank s I J w := by
  cases h : packedCodec q N k p with
  | none =>
    have he := (packedCodec q N k).injective (h.trans (acceptingRank_decode q N k).symm)
    rw [he] at hp
    contradiction
  | some cfg =>
    rcases cfg with _|⟨s,I,J,w⟩
    · have he := (packedCodec q N k).injective (h.trans (rejectingRank_decode q N k).symm)
      rw [he] at hp
      contradiction
    · exact ⟨s,I,J,w,(packedCodec q N k).injective (h.trans (activeRank_decode s I J w).symm)⟩

private theorem checked_active_branch {q c N k : ℕ} (M : Program q c) (hq : 0<q)
    (x : Fin N→Bool) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (p z : Fin (P11.Complexity.WorkTape.size q N k)) (hp : 2≤p.val)
    (hIn : ActiveQueryInput ws q N k p.val z.val)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ImplicitBitResult (activeRecordCompare M hq) x 0 b t ws (packedArcBit M x p z) ImplicitWriterStable := by
  obtain ⟨s,I,J,w,e⟩ := packed_active_representation p hp
  subst p
  obtain ⟨u,out,d,hRun,hData,hLen,hLeft,hRight,hVal,_,hFrame⟩ :=
    active_record_compare_first M x hq b t ws s I J w z hIn hL hRows hR
  exact ⟨u,out,d,hRun,hData,hLen,hLeft,hRight,hVal,fun j hj => hFrame j hj.2 hj.1.2.1⟩

set_option maxHeartbeats 1400000 in
theorem implicit_physical_graph_query_first {q c N k : ℕ} (M : Program q c) (hq : 0<q)
    (x : Fin N→Bool) (mode : DfaRecord) (p z : Fin (width q N k))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hCount : bankNumbers ws implicitStateCount=P11.Complexity.WorkTape.size q N k)
    (hN : bankNumbers ws initN=width q N k)
    (hI : bankNumbers ws implicitRadixInput=N+2) (hJ : bankNumbers ws implicitRadixWork=k+1)
    (hW : bankNumbers ws implicitRadixTape=2^(k+1))
    (hP : bankNumbers ws fjReadState=p.val) (hZ : bankNumbers ws fjReadLetter=z.val)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ImplicitBitResult (implicitPhysicalGraphQuery M hq mode) x 0 b t ws
      (graphRecordBit mode (dagEdge M x) (dagLast q N k) p z) ImplicitWriterStable := by
  cases mode with
  | finalFlag =>
    exact (implicit_graph_final_first M x p z b t ws hCount hN hP h0 h1 hL hRows hR).weaken (fun _ h => h.1)
  | transition =>
    rw [dag_transition_single_observation]
    simp only [localArc_exact,Fin.ext_iff,graph_state_nat]
    have hp := p.isLt.trans_le (le_of_eq (clocked_width_square q N k))
    refine implicit_transition_first (activeSourceFilter (activeRecordCompare M hq)) x 0 b t ws
      (P11.Complexity.WorkTape.size q N k) p.val z.val (packedArcBit M x (stateOf p) (stateOf z))
      (by unfold P11.Complexity.WorkTape.size; omega) hp (hN.trans (clocked_width_square q N k))
      hCount hP hZ h0 h1 hL hRows hR (fun _ h => h.1) ?_
    intro _ hne u out hData hLeft hRight hSrc hDst hKeep
    have hBank : ActiveQueryInput out q N k (stateOf p).val (stateOf z).val :=
      ⟨(hKeep _ (by decide)).trans h0,(hKeep _ (by decide)).trans h1,
        (hKeep _ (by decide)).trans hI,(hKeep _ (by decide)).trans hJ,(hKeep _ (by decide)).trans hW,
        (hKeep _ (by decide)).trans hCount,hSrc,hDst⟩
    exact active_source_first M x (stateOf p) (stateOf z) (fun he => hne (congrArg Fin.val he))
      (activeRecordCompare M hq) 0 b u out hBank.zero hBank.one hBank.source hLeft hData hRight
      (fun _ h => h.1) (fun hs => checked_active_branch M hq x b u out (stateOf p) (stateOf z) hs hBank hLeft hData hRight)

end P13.Diagnostics.ReachabilityDFA
