import P13.PhysicalWideDiagnosticUnpack
import P13.PhysicalAlignedSubtract
import P13.PhysicalRankKind

/-! A raw running diagnostic ordinal is split by physical binary
subtraction followed by the wide eight-division decoder. The kind
of any raw diagnostic ordinal also agrees exactly with the two
reserved tags and the running-vertex code. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def diagnosticKind {n m b : ℕ} : Vertex (Fin n) (Fin m) b→RankKind
  | none => .accepting
  | some none => .rejecting -- The start vertex, not machine rejection.
  | some (some _) => .active

theorem diagnostic_ordinal_kind {n m b : ℕ} (ord : Fin (vertexWidth n m b)) :
    ordinalKind ord.val=diagnosticKind (vertexCodec n m b ord) := by
  by_cases hZ : ord.val=0
  · have hEq : ord=lastIndex n m b := Fin.ext (by simpa only [diagnostic_accept_zero] using hZ)
    rw [hEq,diagnostic_accept_zero,lastIndex,Equiv.apply_symm_apply]
    rfl
  by_cases hOne : ord.val=1
  · have hEq : ord=firstIndex n m b := Fin.ext (by simpa only [diagnostic_start_one] using hOne)
    rw [hEq,diagnostic_start_one,firstIndex,Equiv.apply_symm_apply]
    rfl
  simp only [ordinalKind,hZ,hOne,if_false]
  rcases hV : vertexCodec n m b ord with _|(_|v)
  · have he : ord=lastIndex n m b := (vertexCodec n m b).injective
      (hV.trans (Equiv.apply_symm_apply (vertexCodec n m b) accept).symm)
    exact (hZ (congrArg Fin.val he |>.trans (diagnostic_accept_zero n m b))).elim
  · have he : ord=firstIndex n m b := (vertexCodec n m b).injective
      (hV.trans (Equiv.apply_symm_apply (vertexCodec n m b) start).symm)
    exact (hOne (congrArg Fin.val he |>.trans (diagnostic_start_one n m b))).elim
  · rfl

def rawDiagnosticRunning {C : ℕ} (layout : Fin 14↪Fin C) (two : Fin C) : AlignedRoutine :=
  (alignedSubtract two (layout 5)).thenCall (wideDiagnosticProgram layout)

theorem raw_diagnostic_running_first {C l n m b : ℕ} (layout : Fin 14↪Fin C) (two : Fin C)
    (j : Fin (l+2)) (x : Fin l→Bool) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (phase : Fin 3) (p q z : Fin n) (a r : Fin m) (S T : Fin n) (fuel : Fin (b+1))
    (hTwo : value (column two ws)=2)
    (hOrdinal : value (column (layout 5) ws)=(runningRank phase p q z a r S T fuel).val)
    (hData : ∀ k,k≠1 → k≠5 → value (column (layout k) ws)=diagnosticInput n m b 0 k)
    (hL : t origin=marker) (hRows : Rows t (origin+1) ws)
    (hR : t (origin+1+C*ws.length)=marker) :
    let raw := (runningRank phase p q z a r S T fuel).val-2
    ∃ u out, AlignedRun (rawDiagnosticRunning layout two) x j (origin+1) (origin+1+C*ws.length)
        ((4*(C*ws.length)+3)+1+(diagnosticModel n m b raw ws.length).2*(4*(C*ws.length)+3)) t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      diagnosticDigits (fun k => value (column (layout k) out))=
        ([fuel.val,T.val,S.val,r.val,a.val,z.val,q.val,p.val],phase.val) ∧
      (∀ k : Fin C,k∉Set.range layout → column k out=column k ws) ∧
      u origin=marker ∧ u (origin+1+C*ws.length)=marker := by
  let raw := (runningRank phase p q z a r S T fuel).val-2
  have hLe : value (column two ws)≤value (column (layout 5) ws) := by
    rw [hTwo,hOrdinal,running_rank_value]
    omega
  obtain ⟨v,middle,hSub,hMid,hML,hRaw,hKeep,hLeft,hRight⟩ :=
    aligned_subtract_first two (layout 5) x j origin t ws hLe hL hRows hR
  have hPrep (k : Fin 14) (hk : k≠1) :
      value (column (layout k) middle)=diagnosticInput n m b raw k := by
    by_cases h5 : k=5
    · subst k
      rw [hRaw,hTwo,hOrdinal]
      rfl
    · rw [hKeep _ (fun he => h5 (layout.injective he)), hData _ hk h5]
      unfold diagnosticInput
      have hK : k.val≠5 := fun he => h5 (Fin.ext he)
      split <;> try rfl
      exact (hK (by assumption)).elim
  have hEndMarker : v (origin+1+C*middle.length)=marker := by rw [hML]; exact hRight
  obtain ⟨u,out,hRun,hOut,hLen,hFields,hFrame,hLeft',hRight'⟩ :=
    wide_diagnostic_unpack layout j x origin v middle phase p q z a r S T fuel hPrep hLeft hMid hEndMarker
  rw [hML] at hRun hLen hRight'
  refine ⟨u,out,hSub.then hRun,hOut,hLen,hFields,?_,hLeft',hRight'⟩
  intro k hk
  exact (hFrame k hk).trans (hKeep k (fun h => hk ⟨5,h.symm⟩))

end P13.Diagnostics.Indexed.PhysicalAdapter
