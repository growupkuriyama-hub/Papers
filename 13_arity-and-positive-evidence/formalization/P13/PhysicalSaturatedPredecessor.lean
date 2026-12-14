import P13.PhysicalPreparedQuery
import P13.PhysicalConditionalCall
import P13.PhysicalAlignedSubtract

/-! Prepare a nonnegative predecessor in a scratch column without
wraparound. On zero, the physical branch skips the subtraction. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def saturatedPredecessor {C : ℕ} (zero one source dst : Fin C) : AlignedRoutine :=
  (copyRoutine zero [(source,dst)]).thenCall
    (conditionalCall zero [(dst,zero,false)] (alignedSubtract one dst) .skip)

theorem saturated_predecessor_first {C n : ℕ} (zero one source dst : Fin C)
    (hZne : zero≠dst) (hOneNe : one≠dst) (x : Fin n→Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hZ : value (column zero ws)=0) (hO : value (column one ws)=1)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (saturatedPredecessor zero one source dst) x i (b+1) (b+1+C*ws.length)
      (3*(4*(C*ws.length)+3)+2) t u ∧ Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column dst out)=value (column source ws)-1 ∧
      (∀ k,k≠dst → column k out=column k ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker := by
  let mid := runCopies [(source,dst)] ws
  let plan : List (RegisterTest C) := [(dst,zero,false)]
  let W := 4*(C*ws.length)+3
  let post := fun (u : ℕ→Symbol) => ∃ out, Rows u (b+1) out ∧ out.length=ws.length ∧
    value (column dst out)=value (column source ws)-1 ∧
    (∀ k,k≠dst → column k out=column k ws) ∧ u b=marker ∧ u (b+1+C*ws.length)=marker
  obtain ⟨s,hC,hRows,hL,hR⟩ := copy_routine_first zero [(source,dst)] x i b t ws hl hw hr
  have hLen : mid.length=ws.length := runCopies_length _ _
  have hDst : column dst mid=column source ws := by
    change column dst (runCopies [(source,dst)] ws)=_
    rw [runCopies_column]
    simp [copyOrigin]
  have hKeep (k : Fin C) (hk : k≠dst) : column k mid=column k ws :=
    runCopies_protect _ _ k (fun ab ha he => by simp at ha; exact hk (he.trans (congrArg Prod.snd ha)))
  have hZ' : value (column zero mid)=0 := (congrArg value (hKeep zero hZne)).trans hZ
  have hO' : value (column one mid)=1 := (congrArg value (hKeep one hOneNe)).trans hO
  have hR' : s (b+1+C*mid.length)=marker := by rw [hLen]; exact hR
  have hSelected : ∀ y, Rows y (b+1) mid →
      (∀ k,k≤b ∨ b+C*mid.length<k → y k=s k) →
      ∃ u, AlignedRun (selectedRoutine (alignedSubtract one dst) .skip (plan.all (registerTest mid)))
        x i (b+1) (b+1+C*mid.length) W y u ∧ post u := by
    intro y hY hFrame
    have hLeft : y b=marker := (hFrame b (.inl le_rfl)).trans hL
    have hRight : y (b+1+C*mid.length)=marker := (hFrame _ (.inr (by omega))).trans hR'
    by_cases h0 : value (column source ws)=0
    · have hTest : plan.all (registerTest mid)=false := by
        simp [plan,registerTest,hDst,hZ',h0]
      rw [hTest]
      have hSkip : AlignedRun .skip x i (b+1) (b+1+C*mid.length) W y y :=
        ⟨⟨AlignedRoutine.skip.code.initial,[],by simp,.nil (by change b+1≤b+1+C*mid.length; omega),.done rfl⟩⟩
      refine ⟨y,hSkip,mid,hY,hLen,?_,hKeep,hLeft,?_⟩
      · rw [hDst,h0]
      · rwa [←hLen]
    · have hTest : plan.all (registerTest mid)=true := by simp [plan,registerTest,hDst,hZ',h0]
      rw [hTest]
      have hPos : value (column one mid)≤value (column dst mid) := by
        rw [hO',hDst]
        omega
      obtain ⟨z,out,hSub,hOut,hN,hVal,hKeep',hL',hR''⟩ :=
        aligned_subtract_first one dst x i b y mid hPos hLeft hY hRight
      rw [hDst,hO'] at hVal
      rw [hLen] at hR'' hN
      have hSub' : AlignedRun (alignedSubtract one dst) x i (b+1) (b+1+C*mid.length) W y z := by
        dsimp [W]
        rw [←hLen]
        exact hSub
      exact ⟨z,hSub',out,hOut,hN,hVal,(fun k hk => (hKeep' k hk).trans (hKeep k hk)),hL',hR''⟩
  obtain ⟨u,hRun,hPost⟩ := conditional_guard_call zero plan (alignedSubtract one dst) .skip
    x i b s mid post hL hRows hR' hSelected
  rw [hLen] at hRun
  obtain ⟨out,hOut,hN,hVal,hKeep',hLeft,hRight⟩ := hPost
  have hh := hC.then hRun
  refine ⟨u,out,?_,hOut,hN,hVal,hKeep',hLeft,hRight⟩
  have hCost : ([(source,dst)].length*(4*(C*ws.length)+3)+1)+
        (plan.length*(4*(C*ws.length)+3)+1+W)=3*(4*(C*ws.length)+3)+2 := by
    dsimp [plan,W]
    omega
  rw [←hCost]
  exact hh

end P13.Diagnostics.Indexed.PhysicalAdapter
