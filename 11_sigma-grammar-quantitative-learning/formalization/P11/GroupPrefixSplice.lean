import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Basic

/-! The group-only step in the marked width bound of §7.2.
Each pair is the old/new group contribution of one candidate subtree
with its following unchanged gap absorbed into both entries. -/

namespace P11.FixedTyping

variable {G : Type*} [Group G]

/-- New prefix times inverse old prefix, in this order even for
nonabelian groups. -/
def prefixRatio (xs : List (G × G)) (i : ℕ) : G :=
  ((xs.take i).map Prod.snd).prod * ((xs.take i).map Prod.fst).prod⁻¹

/-- Replace precisely the contributions at zero-based positions [i,j). -/
def prefixSplice (xs : List (G × G)) (i j : ℕ) : List G :=
  ((xs.take i).map Prod.fst) ++ (((xs.take j).drop i).map Prod.snd) ++
    ((xs.drop j).map Prod.fst)

theorem prefix_product_eq_of_ratio {p p' q q' : G}
    (h : q * p⁻¹ = q' * p'⁻¹) :
    p * q⁻¹ * q' = p' := by
  calc
    p * q⁻¹ * q' = p * q⁻¹ * (q' * p'⁻¹) * p' := by simp [mul_assoc]
    _ = p' := by rw [← h]; simp [mul_assoc]

theorem prefixSplice_preserves_product (xs : List (G × G)) (i j : ℕ) (hij : i ≤ j)
    (hr : prefixRatio xs i = prefixRatio xs j) :
    (prefixSplice xs i j).prod = (xs.map Prod.fst).prod := by
  have htake : xs.take i ++ (xs.take j).drop i = xs.take j := by
    simpa only [List.take_take, Nat.min_eq_left hij] using (List.take_append_drop i (xs.take j))
  have hprefix :
      (((xs.take i).map Prod.fst).prod * (((xs.take j).drop i).map Prod.snd).prod)
        = ((xs.take j).map Prod.fst).prod := by
    have hq : ((xs.take j).map Prod.snd).prod =
        ((xs.take i).map Prod.snd).prod * (((xs.take j).drop i).map Prod.snd).prod := by
      conv_lhs => rw [← htake]
      rw [List.map_append, List.prod_append]
    have h := prefix_product_eq_of_ratio hr
    rw [hq] at h
    simpa [mul_assoc] using h
  have hold : ((xs.take j).map Prod.fst).prod * ((xs.drop j).map Prod.fst).prod =
        (xs.map Prod.fst).prod := by
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  simpa only [prefixSplice, List.prod_append, hprefix] using hold

/-- A finite group guarantees a nonempty replacement interval.
This result concerns group products only, not the surrounding grammar. -/
theorem exists_prefixSplice_preserving_product [Fintype G] (xs : List (G × G))
    (hcard : Fintype.card G ≤ xs.length) :
    ∃ i j, i < j ∧ j ≤ xs.length ∧
      (prefixSplice xs i j).prod = (xs.map Prod.fst).prod := by
  classical
  let f : Fin (xs.length + 1) → G := fun i => prefixRatio xs i.val
  by_cases hf : Function.Injective f
  · have h := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at h
    omega
  · simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    have hlt : i.val < j.val ∨ j.val < i.val := by
      by_contra hn
      apply hne
      apply Fin.ext
      omega
    rcases hlt with hlt | hlt
    · exact ⟨i.val, j.val, hlt, by omega,
        prefixSplice_preserves_product xs _ _ hlt.le hij⟩
    · exact ⟨j.val, i.val, hlt, by omega,
        prefixSplice_preserves_product xs _ _ hlt.le hij.symm⟩

end P11.FixedTyping
