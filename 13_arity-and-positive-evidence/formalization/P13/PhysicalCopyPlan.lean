import P13.PhysicalTableRead.TwoTrackDriverFirstExit

/-! Execute a finite list of register copies without reformatting
the bank or using a random-access operation. This is the shared
adapter for prepared source, target and transition-table fields. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def copyPlan {C : ℕ} (zero : Fin C) (ws : List (Fin C×Fin C)) : Driver C (ws.length+1) 1 where
  entry := 0
  cmd p :=
    match ws[p.val]? with
    | none => ⟨.copy,zero,zero,false⟩
    | some (a,b) => ⟨.copy,a,b,false⟩
  branch p _ _ _ :=
    if h : p.val<ws.length then .next ⟨p.val+1,by omega⟩ .stay else .accept

def copyPlanExit {C : ℕ} (plan : List (Fin C×Fin C)) (p : Fin (plan.length+1)) : Bool :=
  p.val=plan.length

def runCopies {C : ℕ} : List (Fin C×Fin C) → List (Row C) → List (Row C)
  | [],ws => ws
  | (a,b)::ops,ws => runCopies ops (evaluate .copy a b false ws).2

theorem runCopies_length {C : ℕ} (plan : List (Fin C×Fin C)) (ws : List (Row C)) :
    (runCopies plan ws).length=ws.length := by
  induction plan generalizing ws with
  | nil => rfl
  | cons op ops ih => rcases op with ⟨a,b⟩; simp [runCopies,ih]

theorem runCopies_protect {C : ℕ} (plan : List (Fin C×Fin C)) (ws : List (Row C))
    (j : Fin C) (h : ∀ ab∈plan, j≠ab.2) :
    column j (runCopies plan ws)=column j ws := by
  induction plan generalizing ws with
  | nil => rfl
  | cons op ops ih =>
    rcases op with ⟨a,b⟩
    change column j (runCopies ops (evaluate .copy a b false ws).2)=column j ws
    exact (ih _ (fun op hp => h op (.tail _ hp))).trans (other_column .copy a b j false ws (h (a,b) (by simp)))

def copyOrigin {C : ℕ} : List (Fin C×Fin C) → Fin C → Fin C
  | [],p => p
  | (a,b)::ops,p =>
    let q := copyOrigin ops p
    if q=b then a else q

theorem runCopies_column {C : ℕ} (plan : List (Fin C×Fin C)) (ws : List (Row C)) (p : Fin C) :
    column p (runCopies plan ws)=column (copyOrigin plan p) ws := by
  induction plan generalizing ws with
  | nil => rfl
  | cons op ops ih =>
    rcases op with ⟨a,b⟩
    change column p (runCopies ops (evaluate .copy a b false ws).2)=_
    rw [ih]
    by_cases h : copyOrigin ops p=b
    · rw [h,copy_destination]
      simp [copyOrigin,h]
    · rw [other_column .copy a b _ false ws h]
      simp [copyOrigin,h]

theorem copy_plan_until {C n : ℕ} (zero : Fin C) (plan : List (Fin C×Fin C)) (x : Fin n→Bool)
    (i : Fin (n+2)) (ws : List (Row C)) (p : Fin (plan.length+1)) :
    let left := plan.length-p.val
    Until (copyPlan zero plan) x (copyPlanExit plan) ⟨p,i,ws⟩ (List.replicate left 0)
      ⟨Fin.last plan.length,i,runCopies (plan.drop p.val) ws⟩ := by
  generalize hF : plan.length-p.val = fuel
  induction fuel generalizing p ws with
  | zero =>
    have hp : p=Fin.last plan.length := Fin.ext (by have := p.isLt; simp; omega)
    subst p
    simp only [Fin.val_last,List.drop_length,runCopies,List.replicate_zero]
    exact .done (by simp [copyPlanExit])
  | succ f ih =>
    have hlt : p.val<plan.length := by omega
    let next : Fin (plan.length+1) := ⟨p.val+1,by omega⟩
    let step := plan[p.val]
    have hSome : plan[p.val]?=some step := List.getElem?_eq_getElem hlt
    let u := (evaluate .copy step.1 step.2 false ws).2
    have hNext : nextLive (copyPlan zero plan) x ⟨p,i,ws⟩ 0=some ⟨next,i,u⟩ := by
      rcases hStep : step with ⟨a,b⟩
      simp [nextLive,copyPlan,Command.effect,hSome,hlt,next,u,hStep,move]
    have hBefore : copyPlanExit plan p=false := by simp [copyPlanExit,Nat.ne_of_lt hlt]
    have hDrop : plan.drop p.val=step::plan.drop (p.val+1) := by
      exact List.drop_eq_getElem_cons hlt
    have hR : runCopies (plan.drop p.val) ws=runCopies (plan.drop next.val) u := by
      cases hStep : step with
      | mk a b => simp only [hDrop,hStep,runCopies,next,u]
    dsimp only
    rw [List.replicate_succ,hR]
    exact .more hBefore hNext (ih u next (by dsimp [next]; omega))

theorem copy_plan_first {C n : ℕ} (zero : Fin C) (plan : List (Fin C×Fin C)) (x : Fin n→Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := copyPlan zero plan
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol),
      as.length≤plan.length*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) x (nodeExit (copyPlanExit plan)) (driveStart D 0 i (b+1) t) as
        (driveStart D (Fin.last plan.length) i (b+1) u) ∧
      Rows u (b+1) (runCopies plan ws) ∧
      (∀ p,p≤b ∨ b+C*ws.length<p→u p=t p) := by
  have hRun := copy_plan_until zero plan x i ws 0
  simp only [Fin.val_zero,Nat.sub_zero,List.drop_zero] at hRun
  obtain ⟨as,u,hT,hS,hE,hR,hF⟩ := hRun.replay b t hl hw hr
  rw [List.length_replicate] at hT
  exact ⟨as,u,hT,hS,hE,hR,hF⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
