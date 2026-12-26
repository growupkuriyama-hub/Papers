import P13.OrderExample
import Mathlib.Tactic.FinCases

namespace P13.Examples.Order
open P11 P11.FixedTyping P13.TupleContext P13.WordOperator
local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def target : Set (Word A) := Set.range X

private def good (w : List A) : Prop :=
  w.Pairwise (·≤·) ∧ w.count 1=1 ∧ w.count 0=w.count 2

private theorem x_list (n : ℕ) : (X n).toList= List.replicate n 0++[1]++List.replicate n 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FreeMonoid.of (0:A)*X n*FreeMonoid.of 2).toList=_
    rw [FreeMonoid.toList_mul,FreeMonoid.toList_mul,ih,List.replicate_succ,List.replicate_add]
    simp [List.append_assoc,List.replicate_succ]

private theorem x_good (n : ℕ) : good (X n).toList ∧ (X n).toList.count 0=n := by
  rw [x_list]
  simp [good,List.pairwise_append,List.pairwise_replicate,List.mem_replicate,
    List.count_append,List.count_replicate,List.count_cons]

private theorem target_iff (w : Word A) : w∈target ↔ good w.toList := by
  constructor
  · rintro ⟨n,rfl⟩
    exact (x_good n).1
  intro h
  let n := w.toList.count 0
  obtain ⟨⟨hs,he,hb⟩,ha⟩ := x_good n
  have hp : (X n).toList.Perm w.toList := by
    apply List.perm_iff_count.mpr
    intro a
    fin_cases a
    · exact ha
    · exact he.trans h.2.1.symm
    · exact hb.symm.trans (ha.trans h.2.2)
  exact ⟨n,FreeMonoid.toList.injective (List.eq_of_perm_of_sorted hp hs h.1)⟩

private theorem zero_count {a : A} {l : List A} (hn : a∉l) : l.count a=0 :=
  Nat.eq_zero_of_not_pos (fun h => hn (List.count_pos_iff.mp h))

private theorem transfer {l r x y p q : List A} (hx : good (l++x++r)) (hy : good (l++y++r))
    (hp : good (p++x++q)) : good (p++y++q) := by
  obtain ⟨sx,ex,bx⟩ := hx
  obtain ⟨sy,ey,by'⟩ := hy
  obtain ⟨sp,ep,bp⟩ := hp
  simp only [List.count_append] at ex ey bx by' ep bp
  simp only [List.pairwise_append] at sx sy sp
  refine ⟨?_,by simp only [List.count_append]; omega,by simp only [List.count_append]; omega⟩
  have eq (h : x.count 0=y.count 0 ∨ x.count 2=y.count 2) : x=y := by
    apply List.eq_of_perm_of_sorted _ sx.1.2.1 sy.1.2.1
    apply List.perm_iff_count.mpr
    intro a
    fin_cases a
    · change x.count 0=y.count 0; omega
    · change x.count 1=y.count 1; omega
    · change x.count 2=y.count 2; omega
  by_cases hl : (1:A)∈l
  · have h0 : (0:A)∉x := fun h => (by decide : ¬ (1:A)≤0) (sx.1.2.2 1 hl 0 h)
    have h1 : (0:A)∉y := fun h => (by decide : ¬ (1:A)≤0) (sy.1.2.2 1 hl 0 h)
    rw [←eq (.inl ((zero_count h0).trans (zero_count h1).symm))]
    simpa only [List.pairwise_append] using sp
  by_cases hr : (1:A)∈r
  · have h0 : (2:A)∉x := fun h => (by decide : ¬ (2:A)≤1) (sx.2.2 2 (List.mem_append_right _ h) 1 hr)
    have h1 : (2:A)∉y := fun h => (by decide : ¬ (2:A)≤1) (sy.2.2 2 (List.mem_append_right _ h) 1 hr)
    rw [←eq (.inr ((zero_count h0).trans (zero_count h1).symm))]
    simpa only [List.pairwise_append] using sp
  have el := zero_count hl
  have er := zero_count hr
  have hex : (1:A)∈x := List.count_pos_iff.mp (by omega)
  have hle (a : A) (ha : a∈p) : a=0 := by
    have h := sp.1.2.2 a ha 1 hex
    have ne : a≠1 := by
      intro he
      have hh : 0<p.count 1 := List.count_pos_iff.mpr (he ▸ ha)
      omega
    exact (by decide : ∀ j : Fin 3, j ≤ 1 → j ≠ 1 → j = 0) a h ne
  have hge (a : A) (ha : a∈q) : a=2 := by
    have h := sp.2.2 1 (List.mem_append_right _ hex) a ha
    have ne : a≠1 := by
      intro he
      have hh : 0<q.count 1 := List.count_pos_iff.mpr (he ▸ ha)
      omega
    exact (by decide : ∀ j : Fin 3, 1 ≤ j → j ≠ 1 → j = 2) a h ne
  simp only [List.pairwise_append]
  refine ⟨⟨sp.1.1,sy.1.2.1,?_⟩,sp.2.1,?_⟩
  · intro a ha b _
    rw [hle a ha]
    exact (by decide : ∀ j : Fin 3, 0 ≤ j) b
  · intro a _ b hb
    rw [hge b hb]
    exact (by decide : ∀ j : Fin 3, j ≤ 2) a

theorem target_sub : SubOne target typing := by
  rintro x y _ ⟨l,r,hx,hy⟩ p q
  simp only [target_iff,FreeMonoid.toList_mul] at hx hy ⊢
  exact ⟨transfer hx hy,transfer hy hx⟩

private theorem raise_index {K : Finset (Word A)} {m n : ℕ} (ho : Observed K (X (m+1)))
    (d : Derives typing K (name m) (name n)) : Derives typing K (name (m+1)) (name (n+1)) := by
  change Observed K ((letter 0 : PosWord A).val*(name m).val*(letter 2).val) at ho
  exact .split ho (.split ho.left (.letter 0 rfl ho.left.left) d) (.letter 2 rfl ho.right)

theorem full_characteristic : OperatorTexts.Characteristic id (fun K => {w | Generates typing K w})
    target full := by
  constructor
  · intro w hw
    change w∈full at hw
    simp only [full,early,small,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  intro K hf hk
  have hs : SubUpTo typing target 1 := by
    intro d hd hd'
    obtain rfl : d=1 := by omega
    exact (subAt_one_iff _ _).mpr target_sub
  refine Set.Subset.antisymm (EditionDec24.word_operator_sound typing Nat.zero_lt_one hs hk).2 ?_
  have h1 : X 1∈K := hf (by decide)
  have h2 : X 2∈K := hf (by decide)
  have h4 : X 4∈K := hf (by decide)
  have o1 : Observed K (X 1) := ⟨1,1,by simpa only [one_mul,mul_one] using h1⟩
  have o2 : Observed K (X 2) := ⟨1,1,by simpa only [one_mul,mul_one] using h2⟩
  let a := FreeMonoid.of (0 : A)
  let b := FreeMonoid.of (2 : A)
  have even (k : ℕ) : Derives typing K (name 0) (name (2*k)) := by
    induction k with
    | zero => exact .letter 1 rfl ⟨a*a,b*b,h2⟩
    | succ k ih =>
      rw [Nat.mul_succ]
      exact .link (z:=name 2) (a*a) (b*b) rfl h2 h4 (raise_index o2 (raise_index o1 ih))
  rintro w ⟨n,rfl⟩
  by_cases h : n%2=0
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2,by omega⟩
    exact .inl ⟨name 2,name (2*k),h2,rfl,.link (z:=name 0) (a*a) (b*b) rfl h4 h2 (even k)⟩
  · obtain ⟨k,rfl⟩ : ∃ k, n=2*k+1 := ⟨n/2,by omega⟩
    exact .inl ⟨name 1,name (2*k+1),h1,rfl,raise_index o1 (even k)⟩

end P13.Examples.Order
