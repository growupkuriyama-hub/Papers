import P13.TemplateValidation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite exact enumeration of good rule rows. On the sparse side,
a fixed rank and fan-out give a constant row-length cap, since
there are only component variables and every one occurs once. -/
namespace P13.MCFG.TemplateEnumeration
open P11.FixedTyping

variable {U : Type*} [Fintype U] [DecidableEq U]

def exactLists : ℕ→Finset (List U)
  | 0 => {[]}
  | k+1 => (Finset.univ.product (exactLists k)).image (fun p => p.1::p.2)

theorem exactLists_spec (k : ℕ) (x : List U) :
    x∈exactLists k ↔ x.length=k := by
  induction k generalizing x with
  | zero => simp [exactLists]
  | succ k ih =>
    rw [exactLists,Finset.mem_image]
    constructor
    · rintro ⟨⟨u,q⟩,hp,rfl⟩
      simp only [List.length_cons,(ih q).mp (Finset.mem_product.mp hp).2]
    · intro hh
      cases x with
      | nil => simp at hh
      | cons u q =>
        exact ⟨(u,q),Finset.mem_product.mpr ⟨Finset.mem_univ _,(ih q).mpr (Nat.succ.inj hh)⟩,rfl⟩

def listsUpTo (k : ℕ) : Finset (List U) :=
  (Finset.range (k+1)).biUnion (fun j => exactLists j)

theorem listsUpTo_spec (k : ℕ) (x : List U) : x∈listsUpTo k ↔ x.length≤k := by
  rw [listsUpTo,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,hx⟩
    rw [(exactLists_spec i x).mp hx]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · intro hh
    exact ⟨x.length,Finset.mem_range.mpr (Nat.lt_succ_of_le hh),(exactLists_spec _ _).mpr rfl⟩

theorem exactLists_count (k : ℕ) : (exactLists (U:=U) k).card≤(Fintype.card U)^k := by
  induction k with
  | zero => simp [exactLists]
  | succ k ih =>
    rw [exactLists]
    refine Finset.card_image_le.trans ?_
    change ((Finset.univ : Finset U) ×ˢ (exactLists k)).card≤_
    rw [Finset.card_product,Finset.card_univ,pow_succ']
    exact Nat.mul_le_mul_left _ ih

theorem listsUpTo_count (k : ℕ) :
    (listsUpTo (U:=U) k).card≤(k+1)*(Fintype.card U+1)^k := by
  unfold listsUpTo
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (exactLists (U:=U) j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.range (k+1), (Fintype.card U+1)^k := by
      apply Finset.sum_le_sum
      intro j hj
      exact (exactLists_count j).trans ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
    _ = _ := by simp

section Rows

variable {A : Type*} [Fintype A] [DecidableEq A] {n d : ℕ} {arity : Fin n→ℕ}

def rowTable (cap : ℕ) : Finset (Fin d→List (Symbol A arity)) :=
  (Finset.univ : Finset (Fin d→(↑(listsUpTo (U:=Symbol A arity) cap) : Set _))).image
    (fun xs j => (xs j).val)

theorem rowTable_exact (cap : ℕ) (rows : Fin d→List (Symbol A arity)) :
    rows∈rowTable cap ↔ ∀ i, (rows i).length≤cap := by
  constructor
  · intro h
    obtain ⟨xs,_,rfl⟩ := Finset.mem_image.mp h
    exact fun i => (listsUpTo_spec cap (xs i).val).mp (xs i).property
  · intro h
    let xs (i : Fin d) : (↑(listsUpTo (U:=Symbol A arity) cap) : Set _) :=
      ⟨rows i,(listsUpTo_spec cap _).mpr (h i)⟩
    exact Finset.mem_image.mpr ⟨xs,Finset.mem_univ _,rfl⟩

def goodRowTable (cap : ℕ) : Finset (Fin d→List (Symbol A arity)) :=
  (rowTable cap).filter (fun rows => (TemplateValidation.validate rows).isSome)

theorem goodRowTable_sound {cap : ℕ} {rows : Fin d→List (Symbol A arity)}
    (h : rows∈goodRowTable cap) :
    ∃ r : {r : Rule A d arity // r.Ordered ∧ r.NonAdjacent}, r.val.body=rows := by
  have hx := (Finset.mem_filter.mp h).2
  cases he : TemplateValidation.validate rows with
  | none => simp [he] at hx
  | some r => exact ⟨r,TemplateValidation.validate_sound he⟩

theorem goodRowTable_complete (cap : ℕ)
    (r : {r : Rule A d arity // r.Ordered ∧ r.NonAdjacent})
    (h : ∀ i, (r.val.body i).length≤cap) :
    r.val.body∈goodRowTable cap := by
  refine Finset.mem_filter.mpr ⟨(rowTable_exact cap r.val.body).mpr h,?_⟩
  rw [TemplateValidation.validate_complete]
  rfl

omit [Fintype A] [DecidableEq A] in
/-- A candidate with no literal fills has no more components than
the total number of child components. This cap is independent of
the lengths or number of observed words. -/
theorem sparse_row_length (r : Rule A d arity)
    (sparse : ∀ i (a : A), Sum.inl a∉r.body i) (i : Fin d) :
    (r.body i).length≤∑ j : Fin n, arity j := by
  have hn : ∀ a : A, Sum.inl a∉(List.ofFn r.body).flatten := by
    intro a ha
    obtain ⟨p,hp,hin⟩ := List.mem_flatten.mp ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
    exact sparse k a hin
  have hLen {ps : List (Symbol A arity)} (h : ∀ a : A, Sum.inl a∉ps) :
      ps.length=(readVars ps).length := by
    induction ps with
    | nil => rfl
    | cons z ps ih =>
      cases z with
      | inl a => exact (h a List.mem_cons_self).elim
      | inr v =>
        simp only [List.length_cons,readVars,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
  have he := hLen hn
  rw [r.linear.length_eq] at he
  have hEnum : (enumerate arity).length=∑ j : Fin n, arity j := by
    simp only [enumerate,List.length_flatten,List.map_ofFn,Function.comp_def,List.length_ofFn,List.sum_ofFn]
  rw [hEnum] at he
  rw [←he,List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  exact Finset.single_le_sum (f:=fun j => (r.body j).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

end Rows
end P13.MCFG.TemplateEnumeration
