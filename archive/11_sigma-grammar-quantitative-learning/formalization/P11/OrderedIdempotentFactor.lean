import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max

/-! A finite-colour argument supplying only the idempotent interval that
the outside-ideal part of the paper needs. No factorization-forest
existence axiom or external Lean declaration is used. -/

namespace P11.FixedTyping

open Finset

/-- A monochromatic triangle in the increasing order on the vertices. -/
def OrderedTriangle {C : Type*} (c : ℕ → ℕ → C) (v : Finset ℕ) : Prop :=
  ∃ i ∈ v, ∃ j ∈ v, ∃ k ∈ v, i < j ∧ j < k ∧ c i j = c j k ∧ c i k = c j k

theorem orderedTriangle_of_many {C : Type*} [Fintype C] [DecidableEq C]
    (c : ℕ → ℕ → C) (allowed : Finset C) (v : Finset ℕ)
    (hc : ∀ i ∈ v, ∀ j ∈ v, i < j → c i j ∈ allowed)
    (hs : (Fintype.card C + 1) ^ allowed.card < v.card) :
    OrderedTriangle c v := by
  generalize hn : allowed.card = n at hs
  induction n using Nat.strong_induction_on generalizing allowed v with
  | h n ih =>
    classical
    by_contra hbad
    let B := Fintype.card C + 1
    have vne : v.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hs)
    let i := v.min' vne
    have hi : i ∈ v := Finset.min'_mem _ _
    have hlt {j : ℕ} (hj : j ∈ v.erase i) : i < j :=
      lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj).symm
    cases n with
    | zero =>
      have hv : 1 < v.card := by simpa using hs
      have he : 0 < (v.erase i).card := by
        rw [Finset.card_erase_of_mem hi]
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp he
      have hmem := hc i hi j (Finset.mem_of_mem_erase hj) (hlt hj)
      simp [Finset.card_eq_zero.mp hn] at hmem
    | succ n =>
      have hmul : allowed.card * B^n < (v.erase i).card := by
        have hcard : allowed.card ≤ Fintype.card C := Finset.card_le_univ _
        have hv := hs
        change B^(n+1) < v.card at hv
        rw [pow_succ] at hv
        rw [Finset.card_erase_of_mem hi]
        have hpow : 0 < B^n := Nat.pow_pos (Nat.succ_pos _)
        have hstrict : allowed.card * B^n < B * B^n :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hcard) hpow
        rw [Nat.mul_comm B] at hstrict
        omega
      obtain ⟨a, ha, hv⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (f := c i) (fun j hj => hc i hi j (Finset.mem_of_mem_erase hj) (hlt hj)) hmul
      let u := (v.erase i).filter (fun j => c i j = a)
      have hu {j : ℕ} (hj : j ∈ u) : j ∈ v.erase i ∧ c i j = a := Finset.mem_filter.mp hj
      have hv' : B^n < u.card := hv
      have hsub (j : ℕ) (hj : j ∈ u) : j ∈ v := Finset.mem_of_mem_erase (hu hj).1
      have hallowed (j) (hj : j ∈ u) (k) (hk : k ∈ u) (hjk : j < k) :
          c j k ∈ allowed.erase a := by
        refine Finset.mem_erase.mpr ⟨?_, hc j (hsub j hj) k (hsub k hk) hjk⟩
        intro he
        exact hbad ⟨i,hi,j,hsub j hj,k,hsub k hk,hlt (hu hj).1,hjk,
          (hu hj).2.trans he.symm,(hu hk).2.trans he.symm⟩
      have hn' : (allowed.erase a).card = n := by
        rw [Finset.card_erase_of_mem ha, hn]
        omega
      obtain ⟨j,hj,k,hk,l,hl,hjk,hkl,he₁,he₂⟩ :=
        ih n (by omega) (allowed.erase a) u hallowed hn' hv'
      exact hbad ⟨j,hsub j hj,k,hsub k hk,l,hsub l hl,hjk,hkl,he₁,he₂⟩

def intervalFactor {M : Type*} (u : List M) (i j : ℕ) : List M :=
  (u.drop i).take (j-i)

theorem intervalFactor_append {M : Type*} (u : List M) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    intervalFactor u i k = intervalFactor u i j ++ intervalFactor u j k := by
  unfold intervalFactor
  have h : k-i = (j-i)+(k-j) := by omega
  rw [h, List.take_add, List.drop_drop]
  rw [show i+(j-i) = j by omega]

def idempotentIntervalBound (colours : ℕ) : ℕ := (colours+1)^colours

/-- A long sequence of elements contains a nonempty consecutive block
with idempotent product, given with its two cut positions. -/
theorem exists_idempotent_interval {M : Type*} [Monoid M] [Fintype M] (u : List M)
    (hlen : idempotentIntervalBound (Fintype.card M) ≤ u.length) :
    ∃ i j : ℕ, i < j ∧ j ≤ u.length ∧
      (intervalFactor u i j).prod * (intervalFactor u i j).prod =
        (intervalFactor u i j).prod := by
  classical
  let c := fun i j => (intervalFactor u i j).prod
  have hs : (Fintype.card M + 1) ^ (Finset.univ : Finset M).card <
      (Finset.range (u.length+1)).card := by
    simp only [Finset.card_univ, Finset.card_range]
    exact Nat.lt_succ_of_le hlen
  obtain ⟨i,hi,j,hj,k,hk,hij,hjk,h₁,h₂⟩ :=
    orderedTriangle_of_many c Finset.univ _ (fun _ _ _ _ _ => Finset.mem_univ _) hs
  refine ⟨i,k,hij.trans hjk,by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk,?_⟩
  have h : c i k = c i j * c j k := by
    unfold c
    rw [intervalFactor_append u hij.le hjk.le, List.prod_append]
  change c i k * c i k = c i k
  rw [h₂] at ⊢
  rw [h₂,h₁] at h
  exact h.symm

end P11.FixedTyping
