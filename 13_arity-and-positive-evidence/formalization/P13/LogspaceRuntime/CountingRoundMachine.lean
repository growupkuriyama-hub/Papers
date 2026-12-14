import P13.LogspaceRuntime.CountingSurveyMachine

/-! The outer ordinal scan computes a new layer total. Every candidate
runs a separate inner survey, and a return with the wrong total rejects
the entire branch. -/
namespace P11.FixedTyping.LabelledGraph.Stream.Machine

open P11.Complexity.IndexedMachine

variable {Q A : Type*} [DecidableEq Q]

abbrev RoundReg := ℕ × ℕ
abbrev RoundCall (Q : Type*) := Q × Frame ScanReg (WalkReg Q)
abbrev RoundFrame (Q : Type*) := Frame RoundReg (RoundCall Q)

def roundEntry (vertex : ℕ → Q) (n : ℕ) :
    RoundReg → Choice A → Plan RoundReg (RoundCall Q) ℕ
  | (0,c), _ => .answer c
  | (k+1,_), _ => .invoke (vertex k,.inl (n,0,false))

def roundResume (vertex : ℕ → Q) (s : Q) (old : ℕ) :
    RoundReg → ℕ × Bool → Option RoundReg
  | (0,_), _ => none
  | (k+1,c), (v,b) =>
    if v=old then some (k,c+(if s=vertex k ∨ b=true then 1 else 0)) else none

def roundCode (d : Q → A → Q) (vertex : ℕ → Q) (s : Q) (n depth old : ℕ)
    (edge : Q → Q → Bool) : Code (RoundFrame Q) (Choice A) ℕ :=
  driver (paramCode (fun z => scanCode d vertex s depth (fun p => edge p z)))
    (roundEntry vertex n) (roundResume vertex s old)

private theorem round_iter_iff (d : Q → A → Q) (vertex : ℕ → Q) (s : Q)
    (n depth old : ℕ) (edge : Q → Q → Bool) (k c answer : ℕ) :
    Iter (paramCode (fun z => scanCode d vertex s depth (fun p => edge p z)))
      (roundEntry vertex n) (roundResume vertex s old) (k,c) answer ↔
      ∃ v, NextCount d s edge depth old (down vertex n) (down vertex k) v ∧ answer=c+v := by
  induction k generalizing c answer with
  | zero =>
    constructor
    · intro h
      cases h with
      | answer he => exact ⟨0,.done _,by simpa [roundEntry,eq_comm] using he⟩
      | again he => simp [roundEntry] at he
      | invoke he => simp [roundEntry] at he
    · rintro ⟨v,hv,rfl⟩
      simp only [down] at hv
      cases hv
      exact Iter.answer (a:=.inl false) (by simp [roundEntry])
  | succ k ih =>
    constructor
    · intro h
      cases h with
      | answer he => simp [roundEntry] at he
      | again he => simp [roundEntry] at he
      | @invoke _ a i out t _ he hw hr ht =>
        simp [roundEntry] at he
        subst i
        obtain ⟨v,b⟩ := out
        by_cases hv : v=old
        · subst v
          simp [roundResume] at hr
          subst t
          rw [param_run_iff,survey_run_iff] at hw
          obtain ⟨w,h,ha⟩ := (ih _ _).mp ht
          refine ⟨_,.vertex hw h,?_⟩
          simpa only [Nat.add_assoc,Nat.add_comm (ite (s=vertex k ∨ b=true) 1 0) w] using ha
        · simp [roundResume,hv] at hr
    · rintro ⟨v,hw,rfl⟩
      simp only [down] at hw
      cases hw with
      | @vertex _ _ b v hs ht =>
        have hrun := (survey_run_iff d vertex s depth (fun p => edge p (vertex k)) n old b).mpr hs
        refine Iter.invoke (a:=.inl false) (t:=(k,c+(if s=vertex k ∨ b=true then 1 else 0)))
          rfl ((param_run_iff _ _ _ _).mpr hrun)
          (by simp [roundResume]) ((ih _ _).mpr ⟨v,ht,?_⟩)
        simp only [Nat.add_assoc,Nat.add_comm (ite (s=vertex k ∨ b=true) 1 0) v]

theorem round_run_iff (d : Q → A → Q) (vertex : ℕ → Q) (s : Q)
    (n depth old : ℕ) (edge : Q → Q → Bool) (c : ℕ) :
    Run (roundCode d vertex s n depth old edge) (.inl (n,0)) c ↔
      NextCount d s edge depth old (down vertex n) (down vertex n) c := by
  rw [roundCode,driver_iff,round_iter_iff]
  simp

end P11.FixedTyping.LabelledGraph.Stream.Machine
