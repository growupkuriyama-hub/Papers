import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Basic

/-! Algebraic scaffolding for Paper 11, §§1 and 7. Positive words have a
semigroup structure; the empty word is never assigned a semigroup type. -/

namespace KuriyamaMathlib.Foundation.FixedTyping

open FreeMonoid

variable {α S : Type*}

/-- Commuting words admit a common root. Exponents can be zero, so this
also covers the empty word without any additional cases in clients. -/
theorem commute_common_power (x y : FreeMonoid α) (h : x * y = y * x) :
    ∃ r : FreeMonoid α, ∃ m n : ℕ, x = r ^ m ∧ y = r ^ n := by
  generalize he : x.length + y.length = l
  induction l using Nat.strong_induction_on generalizing x y with
  | h l ih =>
    by_cases hx : x = 1
    · exact ⟨y, 0, 1, hx.trans (pow_zero y).symm, (pow_one y).symm⟩
    by_cases hy : y = 1
    · exact ⟨x, 1, 0, (pow_one x).symm, hy.trans (pow_zero x).symm⟩
    have hp : x.toList <+: (x * y).toList := ⟨y.toList, rfl⟩
    have hq : y.toList <+: (x * y).toList := by
      rw [h]
      exact ⟨x.toList, rfl⟩
    have hlx : 0 < x.length := Nat.pos_of_ne_zero (fun h => hx (length_eq_zero.mp h))
    have hly : 0 < y.length := Nat.pos_of_ne_zero (fun h => hy (length_eq_zero.mp h))
    rcases List.prefix_or_prefix_of_prefix hp hq with ⟨t, ht⟩ | ⟨t, ht⟩
    · let z := ofList t
      have hy' : y = x * z := toList.injective ht.symm
      have hc : x * z = z * x := by
        rw [hy'] at h
        exact mul_left_cancel (by simpa only [mul_assoc] using h)
      have hlen : y.length = x.length + z.length := by rw [hy', length_mul]
      rcases ih (x.length + z.length) (by omega) x z hc rfl with ⟨r, m, n, hm, hn⟩
      exact ⟨r, m, m+n, hm, by rw [hy', hm, hn, pow_add]⟩
    · let z := ofList t
      have hx' : x = y * z := toList.injective ht.symm
      have hc : y * z = z * y := by
        rw [hx'] at h
        exact (mul_left_cancel (by simpa only [mul_assoc] using h)).symm
      have hlen : x.length = y.length + z.length := by rw [hx', length_mul]
      rcases ih (y.length + z.length) (by omega) y z hc rfl with ⟨r, m, n, hm, hn⟩
      exact ⟨r, m+n, m, by rw [hx', hm, hn, pow_add], hm⟩

theorem commute_iff_common_power (x y : FreeMonoid α) :
    x * y = y * x ↔ ∃ r : FreeMonoid α, ∃ m n : ℕ, x = r ^ m ∧ y = r ^ n := by
  constructor
  · exact commute_common_power x y
  · rintro ⟨r, m, n, rfl, rfl⟩
    rw [← pow_add, ← pow_add, Nat.add_comm m n]

/-- The nonempty free words under concatenation. -/
def PosWord (α : Type*) := {w : FreeMonoid α // w ≠ 1}

namespace PosWord

instance : Semigroup (PosWord α) where
  mul u v := ⟨u.val * v.val, by
    intro h
    have hu := u.property
    have hlen := congrArg FreeMonoid.length h
    rw [length_mul, length_one] at hlen
    exact hu (length_eq_zero.mp (by omega))⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)

@[simp] theorem val_mul (u v : PosWord α) : (u * v).val = u.val * v.val := rfl

/-- Positive exponentiation indexed by the predecessor of the exponent. -/
def powSucc (w : PosWord α) : ℕ → PosWord α
  | 0 => w
  | k+1 => powSucc w k * w

@[simp] theorem val_powSucc (w : PosWord α) (k : ℕ) :
    (powSucc w k).val = w.val ^ (k+1) := by
  induction k with
  | zero => simp [powSucc]
  | succ k ih => simpa only [powSucc, val_mul, ih] using (pow_succ w.val (k+1)).symm

theorem map_powSucc_idempotent [Semigroup S] (s : PosWord α →ₙ* S)
    (w : PosWord α) (hid : s w * s w = s w) (k : ℕ) : s (powSucc w k) = s w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powSucc, map_mul, ih, hid]

end PosWord

/-- In a positive fibre, commutativity concerns literal words, not equality
of their images (which is automatic inside a fibre). -/
def CommFibre [Semigroup S] (s : PosWord α →ₙ* S) (f : S) : Prop :=
  ∀ x y, s x = f → s y = f → x.val * y.val = y.val * x.val

/-- Positive names of idempotents that commute literally have the same
type. Neither finiteness nor surjectivity is needed for this step. -/
theorem idempotent_images_eq_of_commute [Semigroup S] (s : PosWord α →ₙ* S)
    (u v : PosWord α) (hu : s u * s u = s u) (hv : s v * s v = s v)
    (hc : u.val * v.val = v.val * u.val) : s u = s v := by
  rcases commute_common_power _ _ hc with ⟨r, m, n, hm, hn⟩
  cases m with
  | zero => exact (u.property (hm.trans (pow_zero r))).elim
  | succ m =>
    cases n with
    | zero => exact (v.property (hn.trans (pow_zero r))).elim
    | succ n =>
      have hpow : PosWord.powSucc u n = PosWord.powSucc v m := by
        apply Subtype.ext
        rw [PosWord.val_powSucc, PosWord.val_powSucc, hm, hn, ← pow_mul, ← pow_mul,
            Nat.mul_comm (m+1) (n+1)]
      rw [← PosWord.map_powSucc_idempotent s u hu n, hpow, PosWord.map_powSucc_idempotent s v hv m]

/-- The algebraic reduction in §7: if the fibre over the lower idempotent
is commutative, the upper idempotent must be the same one. Only the
absorption direction used in the paper's proof is needed. -/
theorem idempotent_eq_of_absorption [Semigroup S] (s : PosWord α →ₙ* S)
    (onto : Function.Surjective s) (e f : S) (he : e * e = e) (hf : f * f = f)
    (hfe : f * e = f) (hc : CommFibre s f) : f = e := by
  obtain ⟨u, hu⟩ := onto f
  obtain ⟨v, hv⟩ := onto e
  have huv : s (u * v) = f := by rw [map_mul, hu, hv, hfe]
  have hwords := hc u (u * v) hu huv
  simp only [PosWord.val_mul, ← mul_assoc] at hwords
  have hcomm : u.val * v.val = v.val * u.val := by
    apply mul_left_cancel (a := u.val)
    simpa only [mul_assoc] using hwords
  have hIu : s u * s u = s u := by rwa [hu]
  have hIv : s v * s v = s v := by rwa [hv]
  exact hu.symm.trans ((idempotent_images_eq_of_commute s u v hIu hIv hcomm).trans hv)

end KuriyamaMathlib.Foundation.FixedTyping
