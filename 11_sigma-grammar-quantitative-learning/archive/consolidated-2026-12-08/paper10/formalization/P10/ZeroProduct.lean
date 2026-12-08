import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Find

namespace P10

theorem prod_block_of_equal_prefixes {G : Type*} [Group G] (xs : List G)
    {i j : Nat} (hij : i ≤ j) (h : (xs.take i).prod = (xs.take j).prod) :
    ((xs.drop i).take (j - i)).prod = 1 := by
  conv at h => rhs; rw [← Nat.add_sub_of_le hij, List.take_add, List.prod_append]
  exact mul_left_cancel (by simpa only [mul_one] using h.symm)

theorem noncommutative_zero_product_block {G : Type*} [Group G] [Fintype G]
    (xs : List G) (hlen : Fintype.card G ≤ xs.length) :
    ∃ i j : Nat, i < j ∧ j ≤ xs.length ∧ ((xs.drop i).take (j - i)).prod = 1 := by
  classical
  let f : Fin (xs.length + 1) → G := fun i => (xs.take i.val).prod
  have hn : ¬ Function.Injective f := by
    intro hi
    have hc := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin] at hc
    omega
  have hc : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra h
    push_neg at h
    exact hn (fun _ _ he => h _ _ he)
  obtain ⟨i, j, he, hn⟩ := hc
  have hne : i.val ≠ j.val := fun hh => hn (Fin.ext hh)
  have hi : i.val ≤ xs.length := by have := i.isLt; omega
  have hj : j.val ≤ xs.length := by have := j.isLt; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i.val,j.val,hlt,hj,prod_block_of_equal_prefixes xs hlt.le he⟩
  · exact ⟨j.val,i.val,hgt,hi,prod_block_of_equal_prefixes xs hgt.le he.symm⟩

def ZeroProductBound (G : Type*) [Group G] (d : Nat) : Prop :=
  ∀ xs : List G, d ≤ xs.length → ∃ ys : List G, List.Sublist ys xs ∧ ys ≠ [] ∧ ys.prod = 1

theorem group_card_zeroProductBound (G : Type*) [Group G] [Fintype G] :
    ZeroProductBound G (Fintype.card G) := by
  intro xs hx
  obtain ⟨i,j,hi,hj,h⟩ := noncommutative_zero_product_block xs hx
  let ys := (xs.drop i).take (j-i)
  refine ⟨ys, (List.take_sublist (j-i) (xs.drop i)).trans (List.drop_sublist i xs), ?_, h⟩
  have hlen : ys.length = j-i := by
    unfold ys
    apply List.length_take_of_le
    simp only [List.length_drop]
    omega
  intro he
  rw [he] at hlen
  simp only [List.length_nil] at hlen
  omega

-- Multiplicative convention for the classical abelian Davenport constant.
noncomputable def davenport (G : Type*) [CommGroup G] [Fintype G] : Nat :=
  open Classical in
  Nat.find (show ∃ d, ZeroProductBound G d from
    ⟨Fintype.card G, group_card_zeroProductBound G⟩)

theorem davenport_spec (G : Type*) [CommGroup G] [Fintype G] :
    ZeroProductBound G (davenport G) := by
  classical
  exact Nat.find_spec (show ∃ d, ZeroProductBound G d from
    ⟨Fintype.card G, group_card_zeroProductBound G⟩)

theorem davenport_le_card (G : Type*) [CommGroup G] [Fintype G] :
    davenport G ≤ Fintype.card G := by
  classical
  exact Nat.find_min'
    (show ∃ d, ZeroProductBound G d from ⟨Fintype.card G, group_card_zeroProductBound G⟩)
    (group_card_zeroProductBound G)

end P10
