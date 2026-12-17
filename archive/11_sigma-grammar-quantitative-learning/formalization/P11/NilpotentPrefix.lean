import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.GroupWithZero.Basic

/-! The finite prefix argument in Theorem 7.1, after forming the quotient
with an absorbing zero. A multiplicatively closed predicate describes
the quotient classes under consideration; it need not contain one. -/

namespace P11.FixedTyping

variable {Q : Type*} [MonoidWithZero Q]

theorem eq_zero_of_mul_absorbs_nilpotent {p q : Q} (h : p * q = p)
    {m : ℕ} (hm : q ^ m = 0) : p = 0 := by
  have hp (k : ℕ) : p * q ^ k = p := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, h]
  simpa only [hm, mul_zero] using (hp m).symm

private theorem list_prod_mem_of_closed {P : Q → Prop}
    (hmul : ∀ {x y}, P x → P y → P (x * y))
    (xs : List Q) (hne : xs ≠ []) (hmem : ∀ x ∈ xs, P x) : P xs.prod := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simpa using hmem x (by simp)
    | cons y ys =>
      rw [List.prod_cons]
      exact hmul (hmem x (by simp)) (ih (by simp) (fun q hq => hmem q (by simp [hq])))

/-- A sufficiently long product of classes in a multiplicatively
closed nilpotent subset must be zero. No commutativity is needed. -/
theorem prod_eq_zero_of_long_nilpotent [Fintype Q] {P : Q → Prop}
    (hmul : ∀ {x y}, P x → P y → P (x * y))
    (hnil : ∀ x, P x → ∃ m : ℕ, x ^ m = 0)
    (xs : List Q) (hmem : ∀ x ∈ xs, P x) (hcard : Fintype.card Q < xs.length) :
    xs.prod = 0 := by
  classical
  let f : Fin xs.length → Q := fun i => (xs.take (i.val+1)).prod
  by_cases hf : Function.Injective f
  · have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at hc
    omega
  · simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    have hnorm (a b : Fin xs.length) (hab : a.val < b.val) (heq : f a = f b) :
        xs.prod = 0 := by
      let u := xs.take (a.val+1)
      let v := (xs.take (b.val+1)).drop (a.val+1)
      have happ : u ++ v = xs.take (b.val+1) := by
        simpa only [u, v, List.take_take, Nat.min_eq_left (show a.val+1 ≤ b.val+1 by omega)]
          using (List.take_append_drop (a.val+1) (xs.take (b.val+1)))
      have hv : v ≠ [] := by
        have hb := b.isLt
        have hlen : v.length = b.val+1 - (a.val+1) := by
          simp only [v, List.length_drop, List.length_take, Nat.min_eq_left (show b.val+1 ≤ xs.length by omega)]
        intro h
        rw [h, List.length_nil] at hlen
        omega
      have hvP : P v.prod := list_prod_mem_of_closed hmul v hv
        (fun x hx => hmem x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
      have he : u.prod * v.prod = u.prod := by
        rw [← List.prod_append, happ]
        exact heq.symm
      obtain ⟨m, hm⟩ := hnil _ hvP
      have hz : u.prod = 0 := eq_zero_of_mul_absorbs_nilpotent he hm
      rw [← List.take_append_drop (a.val+1) xs, List.prod_append]
      -- The left factor is the nonempty prefix whose collapse was forced.
      change u.prod * (xs.drop (a.val+1)).prod = 0
      rw [hz, zero_mul]
    rcases lt_trichotomy i.val j.val with hi | heq | hj
    · exact hnorm i j hi hij
    · exact (hne (Fin.ext heq)).elim
    · exact hnorm j i hj hij.symm

end P11.FixedTyping
