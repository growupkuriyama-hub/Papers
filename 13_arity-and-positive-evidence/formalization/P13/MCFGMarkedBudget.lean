import P13.MCFGPeriodicClip
import Mathlib.Order.Interval.Finset.Nat

/-! The index budget of a marked run. Its first four copies and
last copy are not eligible donors. Disjoint original stretches
therefore supply at most n-5 copies to the head, even across
interleaved components. -/
namespace P13.MCFG.Record

open P11.FixedTyping
open P11.FixedTyping.LowerCodeWords (len_pow)

variable {A : Type*}

structure Candidate (a : PosWord A) (n : ℕ) where
  start : ℕ
  length : ℕ
  cut : Clip a n start length
  afterMarks : 4*a.val.toList.length≤start
  beforeLast : start+length≤(n-1)*a.val.toList.length

namespace Candidate

variable {a : PosWord A} {n : ℕ}

noncomputable def first (x : Candidate a n) : ℕ :=
  if h : 0<x.cut.copies then Classical.choose (x.cut.aligned h) else 4

theorem first_spec (x : Candidate a n) (h : 0<x.cut.copies) :
    x.start+x.cut.left.length=a.val.toList.length*x.first := by
  unfold first
  rw [dif_pos h]
  exact Classical.choose_spec (x.cut.aligned h)

private theorem powerLen (a : PosWord A) (n : ℕ) :
    (a.val^n).toList.length=a.val.toList.length*n := len_pow _ _

private theorem dpos (a : PosWord A) : 0<a.val.toList.length :=
  Nat.pos_of_ne_zero (fun h => a.property (FreeMonoid.length_eq_zero.mp h))

theorem sliceLen (x : Candidate a n) :
    x.length=x.cut.left.length+a.val.toList.length*x.cut.copies+x.cut.right.length := by
  have hend := x.beforeLast.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 1))
  have hin : x.length≤((a.val^n).toList.drop x.start).length := by
    rw [List.length_drop,powerLen]
    have he : n*a.val.toList.length=a.val.toList.length*n := Nat.mul_comm _ _
    omega
  have he := congrArg List.length x.cut.spells
  rw [List.length_take_of_le hin,List.length_append,List.length_append,powerLen] at he
  exact he

theorem endCopy_le_end (x : Candidate a n) (h : 0<x.cut.copies) :
    a.val.toList.length*(x.first+x.cut.copies)≤x.start+x.length := by
  rw [Nat.mul_add,←x.first_spec h]
  have he := x.sliceLen
  omega

noncomputable def copies (x : Candidate a n) : Finset ℕ :=
  Finset.Ico x.first (x.first+x.cut.copies)

theorem copies_card (x : Candidate a n) : x.copies.card=x.cut.copies := by
  rw [copies,Nat.card_Ico]
  omega

theorem copies_subset (x : Candidate a n) : x.copies ⊆ Finset.Ico 4 (n-1) := by
  intro j hj
  have hh := Finset.mem_Ico.mp hj
  have hp : 0<x.cut.copies := by
    change x.first≤j ∧ j<x.first+x.cut.copies at hh
    omega
  apply Finset.mem_Ico.mpr
  constructor
  · have h₁ := x.afterMarks
    have h₂ := x.first_spec hp
    have hMul : a.val.toList.length*4≤a.val.toList.length*x.first := by
      rw [Nat.mul_comm _ 4,←h₂]
      omega
    exact (Nat.le_of_mul_le_mul_left hMul (dpos a)).trans hh.1
  · have h₁ := (x.endCopy_le_end hp).trans x.beforeLast
    rw [Nat.mul_comm (n-1)] at h₁
    exact hh.2.trans_le (Nat.le_of_mul_le_mul_left h₁ (dpos a))

theorem copies_disjoint {x y : Candidate a n} (order : x.start+x.length≤y.start) :
    Disjoint x.copies y.copies := by
  rw [Finset.disjoint_left]
  intro j hjx hjy
  have hX := Finset.mem_Ico.mp hjx
  have hY := Finset.mem_Ico.mp hjy
  change x.first≤j ∧ j<x.first+x.cut.copies at hX
  change y.first≤j ∧ j<y.first+y.cut.copies at hY
  have hpX : 0<x.cut.copies := by omega
  have hpY : 0<y.cut.copies := by omega
  have he := y.first_spec hpY
  have h₁ := (x.endCopy_le_end hpX).trans order
  have h₂ : x.start+x.length≤a.val.toList.length*y.first := by rw [←he]; omega
  have hd := Nat.le_of_mul_le_mul_left ((x.endCopy_le_end hpX).trans h₂) (dpos a)
  omega

noncomputable def pool (xs : List (Candidate a n)) : Finset ℕ :=
  xs.foldr (fun x s => x.copies ∪ s) ∅

theorem mem_pool (xs : List (Candidate a n)) (k : ℕ) :
    k∈pool xs ↔ ∃ x∈xs, k∈x.copies := by
  induction xs with
  | nil => simp [pool]
  | cons x xs ih =>
    change k∈x.copies ∪ pool xs ↔ _
    simp only [Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (hx | ⟨y,hy,hk⟩)
      · exact ⟨x,.inl rfl,hx⟩
      · exact ⟨y,.inr hy,hk⟩
    · rintro ⟨y,(rfl | hy),hk⟩
      · exact .inl hk
      · exact .inr ⟨y,hy,hk⟩

theorem pool_card {xs : List (Candidate a n)}
    (ordered : xs.Pairwise fun x y => x.start+x.length≤y.start) :
    (pool xs).card=(xs.map fun x => x.cut.copies).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp ordered
    have hd : Disjoint x.copies (pool xs) := by
      rw [Finset.disjoint_left]
      intro k hx hy
      obtain ⟨y,hy,hk⟩ := (mem_pool xs k).mp hy
      exact Finset.disjoint_left.mp (copies_disjoint (hp.1 y hy)) hx hk
    change (x.copies ∪ pool xs).card=x.cut.copies+(xs.map fun x => x.cut.copies).sum
    rw [Finset.card_union_of_disjoint hd,copies_card,ih hp.2]

private theorem moved_le_full (xs : List (Candidate a n)) :
    (xs.map fun x => x.cut.moved).sum≤(xs.map fun x => x.cut.copies).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (Nat.sub_le _ _) ih

theorem movable_le {xs : List (Candidate a n)}
    (ordered : xs.Pairwise fun x y => x.start+x.length≤y.start) :
    (xs.map fun x => x.cut.moved).sum ≤ n-5 := by
  have hsub : pool xs ⊆ Finset.Ico 4 (n-1) := by
    intro k hk
    obtain ⟨z,_,hz⟩ := (mem_pool xs k).mp hk
    exact z.copies_subset hz
  have h₁ := Finset.card_le_card hsub
  rw [pool_card ordered,Nat.card_Ico] at h₁
  have h₂ := moved_le_full xs
  omega

/-- The total collected power can be read at the head of the
original run. Its remainder includes at least four original
copies, to be used as positive gaps. -/
theorem gathered_head_occurs {xs : List (Candidate a n)} (hn : 5≤n)
    (ordered : xs.Pairwise fun x y => x.start+x.length≤y.start) :
    let m := (xs.map fun x => x.cut.moved).sum
    ∃ r : ℕ, 4≤r ∧ a.val^n=a.val^(m+1)*a.val^r := by
  have h := movable_le ordered
  apply head_has_margin
  omega

end Candidate
end P13.MCFG.Record
