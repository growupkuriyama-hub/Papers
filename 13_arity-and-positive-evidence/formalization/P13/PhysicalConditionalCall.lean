import P13.PhysicalGuardPlan
import P13.PhysicalSerial
import P13.PhysicalOutcomeLink

/-! Branch from the real result of a physical register guard to
one of two aligned calls without moving either head or copying
the workspace. Both branches can have different control sizes. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)

def branchRoutine (a b : AlignedRoutine) : AlignedRoutine where
  control := a.control+b.control
  code := ⟨leftPC a.code.initial, fun p i w c =>
    match finSumFinEquiv.symm p with
    | .inl k => mapOp leftPC (a.code.action k i w c)
    | .inr k => mapOp rightPC (b.code.action k i w c)⟩
  stop := outcomeExit a.stop b.stop

def selectedRoutine (a b : AlignedRoutine) : Bool→AlignedRoutine
  | true => a
  | false => b

def selectedPC (a b : AlignedRoutine) (ok : Bool) :
    Fin (selectedRoutine a b ok).control→Fin (branchRoutine a b).control :=
  match ok with
  | true => leftPC
  | false => rightPC

theorem branch_action (a b : AlignedRoutine) (ok : Bool) (p : Fin (selectedRoutine a b ok).control)
    (i : InputSymbol) (w : Symbol) (c : Fin 1) :
    (branchRoutine a b).code.action (selectedPC a b ok p) i w c =
      mapOp (selectedPC a b ok) ((selectedRoutine a b ok).code.action p i w c) := by
  cases ok <;> simp [branchRoutine,selectedPC,selectedRoutine,leftPC,rightPC]

theorem branch_step {n : ℕ} (a b : AlignedRoutine) (ok : Bool) (x : Fin n→Bool)
    (p : Config (selectedRoutine a b ok).control n) (c : Fin 1) :
    TwoTrack.step (branchRoutine a b).code x (mapConfig (selectedPC a b ok) p) c=
      mapConfig (selectedPC a b ok) (TwoTrack.step (selectedRoutine a b ok).code x p c) := by
  rcases p with _|(_|⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp only [TwoTrack.step,mapConfig,branch_action]
  cases (selectedRoutine a b ok).code.action s (readInput x i) (t j) c with
  | accept => rfl
  | reject => rfl
  | next k z di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj]

theorem branch_stops {n : ℕ} (a b : AlignedRoutine) (ok : Bool)
    (p : Config (selectedRoutine a b ok).control n) :
    atExit (branchRoutine a b).stop (mapConfig (selectedPC a b ok) p)=
      atExit (selectedRoutine a b ok).stop p := by
  cases ok
  · exact outcome_right a.stop b.stop p
  · exact outcome_left a.stop b.stop p

theorem branch_replay {n cap : ℕ} (a b : AlignedRoutine) (ok : Bool) (x : Fin n→Bool)
    {p z : Config (selectedRoutine a b ok).control n} {w : List (Fin 1)}
    (hS : BoundedTrace (selectedRoutine a b ok).code x cap p w)
    (hE : FirstExit (selectedRoutine a b ok).code x (selectedRoutine a b ok).stop p w z) :
    BoundedTrace (branchRoutine a b).code x cap (mapConfig (selectedPC a b ok) p) w ∧
      FirstExit (branchRoutine a b).code x (branchRoutine a b).stop
        (mapConfig (selectedPC a b ok) p) w (mapConfig (selectedPC a b ok) z) := by
  induction hE with
  | done he =>
    exact ⟨.nil (by simpa only [head_mapConfig] using hS.initial_head_le),.done (by rwa [branch_stops])⟩
  | @more p c rest z hn _ ih =>
    cases hS with
    | cons hb ht =>
      obtain ⟨hA,hB⟩ := ih ht
      exact ⟨.cons (by simpa only [head_mapConfig] using hb) (by rwa [branch_step]),
        .more (by rwa [branch_stops]) (by rwa [branch_step])⟩

def guardRoutine {C : ℕ} (zero : Fin C) (plan : List (RegisterTest C)) : AlignedRoutine :=
  ⟨(plan.length+2)*Wide.size C,drive (guardDriver zero plan),nodeExit (guardDone plan)⟩

def guardTag {C : ℕ} (plan : List (RegisterTest C)) (pc : Fin ((plan.length+2)*Wide.size C)) : Bool :=
  (finProdFinEquiv (m:=plan.length+2) (n:=Wide.size C)).symm pc |>.1.val == plan.length

def conditionalResume {C : ℕ} (plan : List (RegisterTest C)) (a b : AlignedRoutine)
    (pc : Fin ((plan.length+2)*Wide.size C)) : Fin (branchRoutine a b).control :=
  let ok := guardTag plan pc
  selectedPC a b ok (selectedRoutine a b ok).code.initial

def conditionalCall {C : ℕ} (zero : Fin C) (plan : List (RegisterTest C))
    (a b : AlignedRoutine) : AlignedRoutine where
  control := (guardRoutine zero plan).control+(branchRoutine a b).control
  code := link (guardRoutine zero plan).code (branchRoutine a b).code
    (guardRoutine zero plan).stop (conditionalResume plan a b)
  stop := secondExit (branchRoutine a b).stop

theorem guard_tag_exact {C : ℕ} (plan : List (RegisterTest C)) (ok : Bool)
    (pc : Fin (Wide.size C)) : guardTag plan (drivePC (guardReturn plan ok) pc)=ok := by
  simp only [guardTag,drivePC,Equiv.symm_apply_apply]
  simpa only [beq_iff_eq] using guard_ok_exact plan ok

theorem conditional_guard_call {C n K : ℕ} (zero : Fin C) (plan : List (RegisterTest C))
    (a b : AlignedRoutine) (x : Fin n→Bool) (i : Fin (n+2)) (origin : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (post : (ℕ→Symbol)→Prop)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker)
    (hSelected : ∀ u, ∀ (_ : Rows u (origin+1) ws),
      (∀ p,p≤origin ∨ origin+C*ws.length<p → u p=t p) →
      ∃ z, AlignedRun (selectedRoutine a b (plan.all (registerTest ws))) x i
        (origin+1) (origin+1+C*ws.length) K u z ∧ post z) :
    ∃ z, AlignedRun (conditionalCall zero plan a b) x i (origin+1) (origin+1+C*ws.length)
      (plan.length*(4*(C*ws.length)+3)+1+K) t z ∧ post z := by
  obtain ⟨as,u,hA,hS,hE,hR,hKeep⟩ := guard_first zero plan x i origin t ws hl hw hr
  obtain ⟨z,hRun,hPost⟩ := hSelected u hR hKeep
  obtain ⟨pc,bs,hB,hBS,hBE⟩ := hRun.trace
  let ok := plan.all (registerTest ws)
  let D := guardDriver zero plan
  let sourcePC := drivePC (guardReturn plan ok) ((D.cmd (guardReturn plan ok)).macro (c:=1)).initial
  have hMid : resumeConfig (conditionalResume plan a b) (driveStart D (guardReturn plan ok) i (origin+1) u)=
      mapConfig (selectedPC a b ok) (alignedAt (selectedRoutine a b ok).code.initial i (origin+1) u) := by
    change alignedAt (conditionalResume plan a b sourcePC) i (origin+1) u=_
    unfold conditionalResume
    rw [guard_tag_exact plan ok]
    rfl
  obtain ⟨hRS,hRE⟩ := branch_replay a b ok x hBS hBE
  obtain ⟨hAllS,_⟩ := hE.chain_bounded (guardRoutine zero plan).code (branchRoutine a b).code
    (guardRoutine zero plan).stop (conditionalResume plan a b) x (0 : Fin 1) hS (hMid.symm ▸ hRS)
  have hAllE := linked_first_exit (guardRoutine zero plan).code (branchRoutine a b).code
    (guardRoutine zero plan).stop (branchRoutine a b).stop (conditionalResume plan a b) x
    (0 : Fin 1) hE (hMid.symm ▸ hRE)
  exact ⟨z,⟨⟨rightPC (selectedPC a b ok pc),as++0::bs,by
    simp only [List.length_append,List.length_cons]; omega,hAllS,hAllE⟩⟩,hPost⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
