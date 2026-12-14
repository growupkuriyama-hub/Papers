import P13.PhysicalCounting.DiagnosticInitialProducts
import P13.PhysicalCopyPlan

/-! An exact finite list of register additions, with carry-in
allowed. The physical controller is reused for the footer-length
identity; it never touches a nondestination column. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def sumPlan {C : ℕ} (dst : Fin C) (ops : List (Fin C×Bool)) : Driver C (ops.length+1) 1 where
  entry := 0
  cmd p :=
    match ops[p.val]? with
    | none => ⟨.copy,dst,dst,false⟩
    | some (a,c) => ⟨.add,a,dst,c⟩
  branch p _ _ _ :=
    if h : p.val<ops.length then .next ⟨p.val+1,by omega⟩ .stay else .accept

def sumPlanExit {C : ℕ} (ops : List (Fin C×Bool)) (p : Fin (ops.length+1)) : Bool :=
  p.val=ops.length

def runSums {C : ℕ} (dst : Fin C) : List (Fin C×Bool)→List (Row C)→List (Row C)
  | [],ws => ws
  | (a,c)::ops,ws => runSums dst ops (evaluate .add a dst c ws).2

def sumCharge {C : ℕ} (ops : List (Fin C×Bool)) (ws : List (Row C)) : ℕ :=
  (ops.map (fun p => value (column p.1 ws)+Register.bit p.2)).sum

theorem sum_plan_length {C : ℕ} (dst : Fin C) (ops : List (Fin C×Bool)) (ws : List (Row C)) :
    (runSums dst ops ws).length=ws.length := by
  induction ops generalizing ws with
  | nil => rfl
  | cons op ops ih => obtain ⟨a,c⟩ := op; simp [runSums,ih]

theorem sum_preserves_column {C : ℕ} (dst r : Fin C) (h : r≠dst)
    (ops : List (Fin C×Bool)) (ws : List (Row C)) : column r (runSums dst ops ws)=column r ws := by
  induction ops generalizing ws with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨a,c⟩ := op
    change column r (runSums dst ops (evaluate .add a dst c ws).2)=_
    rw [ih,other_column .add a dst r c ws h]

theorem exact_sum_value {C : ℕ} (dst : Fin C) (ops : List (Fin C×Bool)) (ws : List (Row C))
    (hSrc : ∀ op∈ops,op.1≠dst) (hFit : value (column dst ws)+sumCharge ops ws<2^ws.length) :
    value (column dst (runSums dst ops ws))=value (column dst ws)+sumCharge ops ws := by
  induction ops generalizing ws with
  | nil => simp [runSums,sumCharge]
  | cons op ops ih =>
    obtain ⟨a,c⟩ := op
    let v := (evaluate .add a dst c ws).2
    have hTotal : sumCharge ((a,c)::ops) ws=value (column a ws)+Register.bit c+sumCharge ops ws := rfl
    rw [hTotal] at hFit
    have hA := add_value a dst c ws
    have hVal : value (column dst v)=value (column dst ws)+value (column a ws)+Register.bit c := by
      change value (column dst v)+2^ws.length*Register.bit (evaluate .add a dst c ws).1=_ at hA
      cases hb : (evaluate .add a dst c ws).1
      · simpa [hb,Register.bit] using hA
      · simp [hb,Register.bit] at hA hFit ⊢
        omega
    have hRest : sumCharge ops v=sumCharge ops ws := by
      unfold sumCharge
      congr 1
      apply List.map_congr_left
      intro r hr
      rw [other_column .add a dst r.1 c ws (hSrc r (.tail _ hr))]
    change value (column dst (runSums dst ops v))=_
    rw [ih v (fun p hp => hSrc p (.tail _ hp)),hRest,hVal,hTotal]
    · omega
    · rw [hVal,hRest,eval_length ..]
      omega

theorem sum_plan_until {C N : ℕ} (dst : Fin C) (ops : List (Fin C×Bool))
    (x : Fin N→Bool) (i : Fin (N+2)) (ws : List (Row C)) (p : Fin (ops.length+1)) :
    let fuel := ops.length-p.val
    Until (sumPlan dst ops) x (sumPlanExit ops) ⟨p,i,ws⟩ (List.replicate fuel 0)
      ⟨Fin.last ops.length,i,runSums dst (ops.drop p.val) ws⟩ := by
  generalize he : ops.length-p.val=k
  induction k generalizing p ws with
  | zero =>
    have hp : p=Fin.last ops.length := Fin.ext (by have := p.isLt; simp; omega)
    subst p
    simp only [Fin.val_last,List.drop_length,runSums,List.replicate_zero]
    exact .done (by simp [sumPlanExit])
  | succ k ih =>
    have hlt : p.val<ops.length := by omega
    let q : Fin (ops.length+1) := ⟨p.val+1,by omega⟩
    let op := ops[p.val]
    have ho : ops[p.val]?=some op := List.getElem?_eq_getElem hlt
    let u := (evaluate .add op.1 dst op.2 ws).2
    have hStep : nextLive (sumPlan dst ops) x ⟨p,i,ws⟩ 0=some ⟨q,i,u⟩ := by
      rcases heq : op with ⟨a,c⟩
      simp [nextLive,sumPlan,Command.effect,ho,hlt,q,u,heq,move]
    have hBefore : sumPlanExit ops p=false := by simp [sumPlanExit,Nat.ne_of_lt hlt]
    have hDrop : ops.drop p.val=op::ops.drop (p.val+1) := List.drop_eq_getElem_cons hlt
    have hR : runSums dst (ops.drop p.val) ws=runSums dst (ops.drop q.val) u := by
      cases heq : op with
      | mk a c => simp only [hDrop,heq,runSums,q,u]
    dsimp only
    rw [List.replicate_succ,hR]
    exact .more hBefore hStep (ih u q (by dsimp [q]; omega))

theorem sum_plan_first {C N : ℕ} (dst : Fin C) (ops : List (Fin C×Bool)) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (hl : t b=marker)
    (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    let D := sumPlan dst ops
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol),
      as.length≤ops.length*(4*(C*ws.length)+3) ∧
      BoundedTrace (drive D) x (b+1+C*ws.length) (driveStart D 0 i (b+1) t) as ∧
      FirstExit (drive D) x (nodeExit (sumPlanExit ops)) (driveStart D 0 i (b+1) t) as
        (driveStart D (Fin.last ops.length) i (b+1) u) ∧
      Rows u (b+1) (runSums dst ops ws) ∧ (∀ p,p≤b ∨ b+C*ws.length<p→u p=t p) := by
  have h := sum_plan_until dst ops x i ws 0
  simp only [Fin.val_zero,Nat.sub_zero,List.drop_zero] at h
  obtain ⟨as,u,hT,hB,hE,hD,hK⟩ := h.replay b t hl hw hr
  rw [List.length_replicate] at hT
  exact ⟨as,u,hT,hB,hE,hD,hK⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
