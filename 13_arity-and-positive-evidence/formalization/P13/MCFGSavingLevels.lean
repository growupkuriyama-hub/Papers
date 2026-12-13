import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup

/-! Numerical part of the postorder savings lemma. Repeated savings
are counted once, and the final positive remainder is not itself
a fictitious grammar reset. -/
namespace P13.MCFG.Savings

def levels : ℕ → List ℕ → List ℕ
  | a, [] => [a]
  | a, d::ds => a::levels (a+d) ds

theorem mem_start (a : ℕ) (ds : List ℕ) : a∈levels a ds := by
  cases ds <;> exact List.mem_cons_self

theorem mem_ge_base {a x : ℕ} {ds : List ℕ} (h : x∈levels a ds) : a≤x := by
  induction ds generalizing a with
  | nil =>
    rw [List.mem_singleton.mp h]
  | cons d ds ih =>
    change x∈a::levels (a+d) ds at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · exact (Nat.le_add_right _ _).trans (ih h)

theorem levels_card (a : ℕ) (ds : List ℕ) :
    (levels a ds).toFinset.card = (ds.filter fun d => decide (0<d)).length+1 := by
  induction ds generalizing a with
  | nil => simp [levels]
  | cons d ds ih =>
    by_cases hd : d=0
    · subst d
      simp only [levels,Nat.add_zero,List.toFinset_cons,List.filter_cons,lt_self_iff_false,
        decide_false,Bool.false_eq_true,if_false]
      rw [Finset.card_insert_of_mem (List.mem_toFinset.mpr (mem_start a ds)),ih]
    · have hpos : 0<d := Nat.pos_of_ne_zero hd
      have hno : a∉(levels (a+d) ds).toFinset := by
        intro hmem
        have hl := mem_ge_base (List.mem_toFinset.mp hmem)
        omega
      simp only [levels,List.toFinset_cons,List.filter_cons,decide_eq_true hpos,if_true,
        List.length_cons,Finset.card_insert_of_not_mem hno,ih]

theorem sum_le_positive_count {T : ℕ} (ds : List ℕ) (h : ∀ d∈ds, d≤T) :
    ds.sum≤(ds.filter fun d => decide (0<d)).length*T := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hRest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    by_cases he : d=0
    · subst d
      simpa using hRest
    · have hp := Nat.pos_of_ne_zero he
      simp only [List.sum_cons,List.filter_cons,decide_eq_true hp,if_true,List.length_cons,Nat.succ_mul]
      omega

/-- The bound in Lemma 4.4(b), without truncation from natural
number division. `rem` is the length of the final replacement. -/
theorem length_le_count_mul {T rem : ℕ} (ds : List ℕ) (h : ∀ d∈ds, d≤T) (hr : rem≤T) :
    ds.sum+rem ≤ (levels 0 ds).toFinset.card*T := by
  rw [levels_card,Nat.succ_mul]
  exact Nat.add_le_add (sum_le_positive_count ds h) hr

theorem find_level {a k T rem : ℕ} (ds : List ℕ) (h : ∀ d∈ds, d≤T)
    (hr : rem≤T) (ha : a≤k) (hk : k<a+ds.sum+rem) :
    ∃ x∈levels a ds, x≤k ∧ k<x+T := by
  induction ds generalizing a with
  | nil =>
    refine ⟨a,mem_start _ _,ha,?_⟩
    simp only [List.sum_nil,Nat.add_zero] at hk
    omega
  | cons d ds ih =>
    by_cases hc : k<a+d
    · have hd := h d List.mem_cons_self
      exact ⟨a,mem_start _ _,ha,by omega⟩
    · have hk' : k<a+d+ds.sum+rem := by
        simpa only [List.sum_cons,Nat.add_assoc] using hk
      obtain ⟨x,hx,hk1,hk2⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
        (Nat.le_of_not_gt hc) hk'
      exact ⟨x,List.mem_cons_of_mem _ hx,hk1,hk2⟩

/-- The largest level not exceeding k exists and is less than T
letters below k; the proof also covers k<T without negative natural
subtraction. -/
theorem greatest_level {k T rem : ℕ} (ds : List ℕ) (h : ∀ d∈ds, d≤T)
    (hr : rem≤T) (hk : k<ds.sum+rem) :
    ∃ x, x∈levels 0 ds ∧ x≤k ∧ k<x+T ∧
      ∀ y∈levels 0 ds, y≤k → y≤x := by
  obtain ⟨x,hx,hx1,hx2⟩ := find_level ds h hr (Nat.zero_le k) (by simpa using hk)
  let Z := (levels 0 ds).toFinset.filter (·≤k)
  have hm : x∈Z := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,hx1⟩
  let y := Z.max' ⟨x,hm⟩
  have hy := Finset.mem_filter.mp (Z.max'_mem ⟨x,hm⟩)
  have hxy : x≤y := Z.le_max' x hm
  refine ⟨y,List.mem_toFinset.mp hy.1,hy.2,by omega,?_⟩
  intro z hz hz'
  exact Z.le_max' z (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz,hz'⟩)

end P13.MCFG.Savings
