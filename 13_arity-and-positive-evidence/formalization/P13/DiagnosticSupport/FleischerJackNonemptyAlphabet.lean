import P13.DiagnosticSupport.FleischerJack

/-! The same printed construction works with an accepting initial
state as long as the source alphabet has a letter. At the initial
live/dead pair both reset names are distinct self loops, and any
ordinary letter immediately merges the pair. No delayed table is
needed on this source domain. -/
namespace P13.Diagnostics.FleischerJack
open P11.FixedTyping.LabelledGraph

theorem final_start_internal_branch {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (f : Fin n→Bool) (hm : 0<m) (h₀ : f q₀=true) :
    ∃ p, Mergeable (table d q₀ f) p ∧ InternalBranch (pairStep (table d q₀ f)) p := by
  have hn : 0<n := Nat.zero_lt_of_lt q₀.isLt
  let p : Fin (n*n+1) := ⟨n*q₀.val+1,by
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left q₀.isLt hn) _⟩
  let a : Fin (m*n+2) := ⟨m*n,by omega⟩
  let b : Fin (m*n+2) := ⟨m*n+1,by omega⟩
  let T := table d q₀ f
  have hPos : p.val≠0 := by dsimp [p]; omega
  have hQ : (p.val-1)/n=q₀.val := by
    change (n*q₀.val+1-1)/n=q₀.val
    rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hn]
  have hFinal : numericFinal f q₀.val=true := by simp [numericFinal,q₀.isLt,h₀]
  have hDead (c : Fin (m*n+2)) : T 0 c=0 := by
    apply Fin.ext
    rw [←numeric_cell_value d q₀ f 0 c]
    simp [numericJob,NumericJob.result]
  have hReset (c : Fin (m*n+2)) (h : m*n≤c.val) : T p c=p := by
    apply Fin.ext
    rw [←numeric_cell_value d q₀ f p c]
    simp [numericJob,hPos,h,hQ,NumericJob.result,hFinal,p,Nat.mul_div_cancel_left _ hn]
  have hReg : T p 0=0 := by
    apply Fin.ext
    rw [←numeric_cell_value d q₀ f p 0]
    have hh : ¬m*n≤0 := Nat.not_le_of_gt (Nat.mul_pos hm hn)
    simp only [numericJob,hPos,if_false,Fin.val_zero,hh]
    split <;> simp [NumericJob.result,hQ,hFinal]
  have ha : pairStep T (p,0) a=(p,0) := by simp [pairStep,hReset a (by rfl),hDead]
  have hb : pairStep T (p,0) b=(p,0) := by simp [pairStep,hReset b (by dsimp [b]; omega),hDead]
  have hOrdinary : pairStep T (p,0) 0=(0,0) := by simp [pairStep,hReg,hDead]
  have hNe : a≠b := by intro he; have h := congrArg Fin.val he; dsimp [a,b] at h; omega
  refine ⟨(p,0),⟨?_,0,[0],hOrdinary⟩,a,b,hNe,⟨[],ha⟩,⟨[],hb⟩⟩
  intro he
  exact hPos (congrArg Fin.val he)

theorem table_condition_iff_empty_nonempty_alphabet {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (f : Fin n→Bool) (hm : 0<m) :
    TableCondition (table d q₀ f) ↔ ¬accepted d q₀ f := by
  cases h₀ : f q₀
  · exact table_condition_iff_empty d q₀ f h₀
  · have hAccept : accepted d q₀ f := ⟨[],h₀⟩
    obtain ⟨K⟩ := generated_ideal_exists (table d q₀ f) (by omega)
    have hBad := (Generated.failure_iff_branch (table d q₀ f) K).mpr (final_start_internal_branch d q₀ f hm h₀)
    exact ⟨fun h => (hBad (h K)).elim,fun h => (h hAccept).elim⟩

end P13.Diagnostics.FleischerJack
