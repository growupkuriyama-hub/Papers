import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Incidence counting for the active triples in the one-hole
exchange lemma. Work with subsets for the first count, so the count
of containing r-sets is counted without ordered duplicates. -/
namespace P13.OneHole
open Finset

theorem active_triple_count {n r : ℕ} (hr : 3≤r) (hn : r≤n)
    (active : Finset (Finset (Fin n))) (hSize : ∀ t∈active, t.card=3)
    (hCover : ∀ F : Finset (Fin n), F.card=r → ∃ t∈active, t⊆F) :
    n.choose 3≤active.card*r.choose 3 := by
  classical
  let covering (t : Finset (Fin n)) := ((univ \ t).powersetCard (r-3)).image (t ∪ ·)
  have hcover : (univ : Finset (Fin n)).powersetCard r ⊆ active.biUnion covering := by
    intro F hF
    have hN := (mem_powersetCard.mp hF).2
    obtain ⟨t,ht,hSub⟩ := hCover F hN
    refine mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨F\t,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩⟩
    · intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
    · rw [card_sdiff hSub,hN,hSize t ht]
    · exact union_sdiff_of_subset hSub
  let C := (n-3).choose (r-3)
  have hC : 0<C := Nat.choose_pos (by omega)
  have hCard (t : Finset (Fin n)) (ht : t∈active) : (covering t).card≤C := by
    calc
      _ ≤ ((univ \ t).powersetCard (r-3)).card := card_image_le
      _ = C := by rw [card_powersetCard,card_sdiff (subset_univ _),card_univ,Fintype.card_fin,hSize t ht]
  have h := (card_le_card hcover).trans (card_biUnion_le_card_mul active covering C hCard)
  rw [card_powersetCard,card_univ,Fintype.card_fin] at h
  have h' : n.choose 3*C≤(active.card*r.choose 3)*C := by
    dsimp only [C]
    rw [←Nat.choose_mul hn hr]
    have hh := Nat.mul_le_mul_right (r.choose 3) h
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
  exact Nat.le_of_mul_le_mul_right h' hC


/-- The outer-pair stage, once each of its fibres is bounded.
This uses no flooring of the lower bound on the number of middles. -/
theorem bound_by_outer_fibres {n r B : ℕ} (hr : 3≤r)
    (active : Finset (Finset (Fin n))) (hSize : ∀ t∈active, t.card=3)
    (hCover : ∀ F : Finset (Fin n), F.card=r → ∃ t∈active, t⊆F)
    (outer : Finset (Fin n) → Finset (Fin n))
    (hOuter : ∀ t∈active, (outer t).card=2)
    (hFibre : ∀ u ∈ (univ : Finset (Fin n)).powersetCard 2,
      (active.filter (fun t => outer t=u)).card≤B) :
    n≤r+3*r.choose 3*B := by
  classical
  by_cases hn : r≤n
  · have hMap (t : Finset (Fin n)) (ht : t∈active) :
        outer t ∈ (univ : Finset (Fin n)).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _,hOuter t ht⟩
    have hc := card_le_mul_card_image_of_maps_to hMap B hFibre
    rw [card_powersetCard,card_univ,Fintype.card_fin] at hc
    have ha := (active_triple_count hr hn active hSize hCover).trans (Nat.mul_le_mul_right (r.choose 3) hc)
    have hmul := Nat.mul_le_mul_right 3 ha
    have he := Nat.choose_mul (n:=n) (k:=3) (s:=2) (by omega) (by decide)
    rw [show (3 : ℕ).choose 2=3 by decide,Nat.choose_one_right] at he
    rw [he] at hmul
    have hb : n.choose 2*(n-2)≤n.choose 2*(3*r.choose 3*B) := by
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hmul
    have hN := Nat.le_of_mul_le_mul_left hb (Nat.choose_pos (by omega : 2≤n))
    omega
  · omega

end P13.OneHole
