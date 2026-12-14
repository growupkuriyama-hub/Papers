import P13.PhysicalCounting.DiagnosticBankPlan

/-! A fixed program parameter can be loaded by a finite sequence of
real increments. The program parameter is baked into the finite
control, not assumed to arrive on the input or from the tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open DiagnosticColumns

theorem plan_effect_append (p q : List BankInstruction) (v : BankNumbers) :
    bankPlanEffect (p++q) v=bankPlanEffect q (bankPlanEffect p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih => exact ih (a.effect v)

theorem plan_safe_append (p q : List BankInstruction) (w : ℕ) (v : BankNumbers) :
    bankPlanSafe w (p++q) v ↔ bankPlanSafe w p v ∧ bankPlanSafe w q (bankPlanEffect p v) := by
  induction p generalizing v with
  | nil => simp [bankPlanSafe,bankPlanEffect]
  | cons a p ih =>
    change (a.safe w v ∧ bankPlanSafe w (p++q) (a.effect v)) ↔
      (a.safe w v ∧ bankPlanSafe w p (a.effect v)) ∧ bankPlanSafe w q (bankPlanEffect p (a.effect v))
    rw [ih,and_assoc]

private theorem inc_series_effect (dst : Fin 128) (n : ℕ) (v : BankNumbers) :
    bankPlanEffect (List.replicate n (.inc dst)) v=Function.update v dst (v dst+n) := by
  induction n generalizing v with
  | zero =>
    simp [bankPlanEffect]
  | succ n ih =>
    rw [List.replicate_succ]
    change bankPlanEffect (List.replicate n (.inc dst)) (Function.update v dst (v dst+1))=_
    rw [ih]
    funext j
    by_cases he : j=dst
    · subst j; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne he]

private theorem inc_series_safe (dst : Fin 128) (hDst : initZero≠dst) (n W : ℕ)
    (v : BankNumbers) (h0 : v initZero=0) (hFit : v dst+n<2^W) :
    bankPlanSafe W (List.replicate n (.inc dst)) v := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    change (v initZero=0 ∧ v dst+1<2^W) ∧
      bankPlanSafe W (List.replicate n (.inc dst)) (Function.update v dst (v dst+1))
    refine ⟨⟨h0,by omega⟩,ih _ (by rwa [Function.update_of_ne hDst]) ?_⟩
    rw [Function.update_self]
    omega

def setBankConstant (dst : Fin 128) (n : ℕ) : List BankInstruction :=
  .copy initZero dst :: List.replicate n (.inc dst)

theorem set_bank_constant_effect (dst : Fin 128) (n : ℕ) (v : BankNumbers) (h0 : v initZero=0) :
    bankPlanEffect (setBankConstant dst n) v=Function.update v dst n := by
  simp [setBankConstant,bankPlanEffect,BankInstruction.effect,copyNumbers,inc_series_effect,h0,
    Function.update_idem]

theorem set_bank_constant_safe (dst : Fin 128) (hDst : initZero≠dst) (n W : ℕ)
    (v : BankNumbers) (h0 : v initZero=0) (hFit : n<2^W) :
    bankPlanSafe W (setBankConstant dst n) v := by
  refine ⟨trivial,inc_series_safe dst hDst n W _ ?_ ?_⟩
  · simpa only [BankInstruction.effect,copyNumbers,Function.update_of_ne hDst] using h0
  · simpa only [BankInstruction.effect,copyNumbers,Function.update_self,h0,zero_add] using hFit

end P13.Diagnostics.Indexed.PhysicalAdapter
