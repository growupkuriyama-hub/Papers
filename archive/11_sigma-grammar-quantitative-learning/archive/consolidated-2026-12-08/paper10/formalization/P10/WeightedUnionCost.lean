import P10.OccurrenceInterning
import Mathlib.Data.Nat.Log

namespace P10.Reconstruction

/-- A union-by-size forest invariant, with the size a nonroot had when
its link was created. Root sizes may increase, but nonroot sizes are frozen. -/
structure SizeForest (n : Nat) where
  parent : Fin n → Fin n
  weight : Fin n → Nat
  positive : ∀ x, 0 < weight x
  bounded : ∀ x, weight x ≤ n
  doubling : ∀ x, parent x ≠ x → 2*weight x ≤ weight (parent x)

def SizeForest.initial (n : Nat) : SizeForest n where
  parent := id
  weight := fun _ => 1
  positive := by simp
  bounded := fun x => Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt x.isLt)
  doubling := fun _ hx => (hx rfl).elim

def SizeForest.link (F : SizeForest n) (small big : Fin n) (hne : small ≠ big)
    (_hs : F.parent small = small) (hb : F.parent big = big)
    (hsize : F.weight small ≤ F.weight big)
    (hbounded : F.weight small + F.weight big ≤ n) : SizeForest n where
  parent := Function.update F.parent small big
  weight := Function.update F.weight big (F.weight small + F.weight big)
  positive := by
    intro x
    by_cases hx : x = big
    · subst x
      simpa [Function.update_self] using Nat.add_pos_left (F.positive small) _
    · simpa [Function.update_of_ne hx] using F.positive x
  bounded := by
    intro x
    by_cases hx : x = big
    · subst x
      simpa [Function.update_self] using hbounded
    · simpa [Function.update_of_ne hx] using F.bounded x
  doubling := by
    intro x hx
    by_cases hxS : x = small
    · subst x
      rw [Function.update_self,Function.update_of_ne hne,Function.update_self]
      omega
    · rw [Function.update_of_ne hxS] at hx ⊢
      have hxB : x ≠ big := fun he => hx (he ▸ hb)
      rw [Function.update_of_ne hxB]
      by_cases hy : F.parent x = big
      · rw [hy,Function.update_self]
        exact (F.doubling x hx).trans (hy ▸ Nat.le_add_left _ _)
      · rw [Function.update_of_ne hy]
        exact F.doubling x hx

def SizeForest.walk (F : SizeForest n) (x : Fin n) : Nat → Fin n
  | 0 => x
  | k+1 => F.parent (F.walk x k)

theorem SizeForest.walk_eq_of_fixed (F : SizeForest n) (x : Fin n) (i : Nat)
    (h : F.parent (F.walk x i) = F.walk x i) (j : Nat) :
    F.walk x (i+j) = F.walk x i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,SizeForest.walk,ih,h]

theorem SizeForest.weight_walk_lower (F : SizeForest n) (x : Fin n) (k : Nat)
    (h : ∀ i < k, F.parent (F.walk x i) ≠ F.walk x i) :
    2^k ≤ F.weight (F.walk x k) := by
  induction k with
  | zero => exact F.positive x
  | succ k ih =>
    rw [Nat.pow_succ',SizeForest.walk]
    exact (Nat.mul_le_mul_left _ (ih (fun i hi => h i (hi.trans (Nat.lt_succ_self _))))).trans
      (F.doubling _ (h k (Nat.lt_succ_self _)))

theorem SizeForest.walk_log_root (F : SizeForest n) (x : Fin n) :
    F.parent (F.walk x n.log2) = F.walk x n.log2 := by
  by_contra h
  have hd (i : Nat) (hi : i < n.log2+1) : F.parent (F.walk x i) ≠ F.walk x i := by
    intro hiRoot
    have e := F.walk_eq_of_fixed x i hiRoot (n.log2-i)
    have he : i+(n.log2-i) = n.log2 := by omega
    rw [he] at e
    exact h (e ▸ hiRoot)
  have hl := (F.weight_walk_lower x _ hd).trans (F.bounded _)
  have hpos : n ≠ 0 := Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt x.isLt)
  have hh := (Nat.le_log2 hpos).mpr hl
  omega

/-- A root query with the explicit logarithmic budget. The model charges
one parent-table read per step plus a final check. -/
def SizeForest.root (F : SizeForest n) (x : Fin n) : Fin n := F.walk x n.log2

theorem SizeForest.root_fixed (F : SizeForest n) (x : Fin n) :
    F.parent (F.root x) = F.root x := F.walk_log_root x

theorem link_sizes_bounded_by_carrier [Fintype V] [DecidableEq V] (B C : Finset V)
    (h : Disjoint B C) : B.card + C.card ≤ Fintype.card V := by
  rw [←Finset.card_union_of_disjoint h,←Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)

end P10.Reconstruction
