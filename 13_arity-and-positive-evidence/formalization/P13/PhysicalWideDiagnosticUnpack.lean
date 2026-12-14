import P13.PhysicalDiagnosticUnpack
import P13.PhysicalWideDivisionSchedule
import P13.PhysicalRegisterEqual

/-! Run the actual diagnostic-vertex decoder on a selected part of
an arbitrary wider tape bank. Other vertices and outer-controller
registers stay untouched, including their stored binary digits. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def wideDiagnosticProgram {C : ℕ} (layout : Fin 14↪Fin C) : AlignedRoutine :=
  serialCalls ((diagnosticDivisions.map (liftDivision layout)).map divCall)

theorem wide_diagnostic_unpack {C l n m b : ℕ} (layout : Fin 14↪Fin C) (j : Fin (l+2))
    (x : Fin l→Bool) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (phase : Fin 3) (p q z : Fin n) (a r : Fin m) (S T : Fin n) (fuel : Fin (b+1))
    (hData : ∀ k,k≠1 → value (column (layout k) ws)=
      diagnosticInput n m b ((runningRank phase p q z a r S T fuel).val-2) k)
    (hL : t origin=marker) (hRows : Rows t (origin+1) ws)
    (hR : t (origin+1+C*ws.length)=marker) :
    let raw := (runningRank phase p q z a r S T fuel).val-2
    ∃ u out, AlignedRun (wideDiagnosticProgram layout) x j (origin+1) (origin+1+C*ws.length)
        ((diagnosticModel n m b raw ws.length).2*(4*(C*ws.length)+3)) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      diagnosticDigits (fun k => value (column (layout k) out))=
        ([fuel.val,T.val,S.val,r.val,a.val,z.val,q.val,p.val],phase.val) ∧
      (∀ k : Fin C,k∉Set.range layout→column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  let raw := (runningRank phase p q z a r S T fuel).val-2
  let vals : Fin C→ℕ := fun k => value (column k ws)
  have hFit : raw<2^ws.length := by
    have h5 := hData 5 (by decide)
    change value (column (layout 5) ws)=raw at h5
    rw [←h5]
    exact column_value_fits _ _
  have hValid := diagnostic_schedule_valid n m b raw ws.length
    (Nat.zero_lt_of_lt p.isLt) (Nat.zero_lt_of_lt a.isLt) hFit
  obtain ⟨res,cost,hStep,hRes,hKeep,hCost⟩ := division_schedule_lift layout 1 hValid vals hData
  obtain ⟨u,out,hRun,hOut,hLen,hValues,hLeft,hRight⟩ := physical_division_schedule (layout 1) _ _ _ hStep
    x j origin t ws rfl (fun _ _ => rfl) hL hRows hR
  obtain ⟨pc,w,hTime,hSpace,hExit⟩ := hRun.trace
  refine ⟨u,out,⟨⟨pc,w,hTime.trans hCost,hSpace,hExit⟩⟩,hOut,hLen,?_,?_,hLeft,hRight⟩
  · have h := fun (k : Fin 14) (hk : k≠1) =>
      (hValues (layout k) (fun he => hk (layout.injective he))).trans (hRes k hk)
    dsimp only [diagnosticDigits]
    rw [h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide),h 9 (by decide),
      h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide)]
    change diagnosticDigits (diagnosticModel n m b raw ws.length).1=_
    rw [diagnostic_division_model]
    exact running_rank_split phase p q z a r S T fuel
  · intro k hk
    have he : k≠layout 1 := fun h => hk ⟨1,h.symm⟩
    apply equal_bits_of_equal_value
    · simpa only [column,List.length_map] using hLen
    · exact (hValues k he).trans (hKeep k hk)

end P13.Diagnostics.Indexed.PhysicalAdapter
