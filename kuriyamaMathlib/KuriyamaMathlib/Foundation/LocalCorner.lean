import KuriyamaMathlib.Foundation.FibreWords
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! The algebraic threshold in Paper 11, §7.
The proof works directly in the local monoid: a repeated prefix absorbs
an idempotent power of the intervening product. No quotient or global
group-coordinate homomorphism is required. -/

namespace KuriyamaMathlib.Foundation.FixedTyping

variable {S : Type*} [Semigroup S]

/-- The corner at e, represented by the elements fixed on both sides.
For an idempotent e, this is exactly eSe. -/
def Corner (e : S) := {x : S // e * x = x ∧ x * e = x}

namespace Corner

variable {e : S}

instance [Finite S] : Finite (Corner e) :=
  Finite.of_injective Subtype.val Subtype.val_injective

instance [DecidableEq S] [Fintype S] : Fintype (Corner e) :=
  Subtype.fintype _

def monoid (e : S) (he : e * e = e) : Monoid (Corner e) where
  one := ⟨e, he, he⟩
  mul x y := ⟨x.val * y.val, by
    constructor
    · rw [← mul_assoc, x.property.1]
    · rw [mul_assoc, y.property.2]⟩
  one_mul x := Subtype.ext x.property.1
  mul_one x := Subtype.ext x.property.2
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)

variable (he : e * e = e)

theorem val_one : letI := monoid e he; (1 : Corner e).val = e := rfl

theorem val_mul (x y : Corner e) :
    letI := monoid e he; (x * y).val = x.val * y.val := rfl

def sandwich (x : S) : Corner e :=
  ⟨e * x * e, by
    constructor
    · rw [← mul_assoc, ← mul_assoc, he]
    · rw [mul_assoc (e * x), he]⟩

@[simp] theorem val_sandwich (x : S) : (sandwich he x).val = e * x * e := rfl

theorem sandwich_val (x : Corner e) : sandwich he x.val = x := by
  apply Subtype.ext
  simp only [val_sandwich, x.property.1, x.property.2]

theorem card_le [Fintype S] [DecidableEq S] :
    Fintype.card (Corner e) ≤ Fintype.card S :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end Corner

section FiniteMonoid

variable {M : Type*} [Monoid M] [Finite M]

private theorem finFun_repeat {A : Type*} [Fintype A] (f : ℕ → A) :
    ∃ i j, i < j ∧ j ≤ Fintype.card A ∧ f i = f j := by
  classical
  let g : Fin (Fintype.card A + 1) → A := fun i => f i.val
  by_cases hg : Function.Injective g
  · have hc := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin] at hc
    omega
  · simp only [Function.Injective, not_forall] at hg
    obtain ⟨i, j, hij, hn⟩ := hg
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ⟨i.val, j.val, h, by have := j.isLt; omega, hij⟩
    · exact (hn (Fin.ext h)).elim
    · exact ⟨j.val, i.val, h, by have := i.isLt; omega, hij.symm⟩

/-- Every element of a finite monoid has an idempotent positive power. -/
theorem exists_pos_idempotent_pow (x : M) : ∃ n : ℕ, 0 < n ∧ x^n * x^n = x^n := by
  letI := Fintype.ofFinite M
  obtain ⟨i, j, hlt, _, heq⟩ := finFun_repeat (fun k : ℕ => x^k)
  let d := j - i
  have hd : 0 < d := by dsimp [d]; omega
  have hperiod : x^i = x^(i+d) := by rwa [show i+d = j by dsimp [d]; omega]
  have hstep (n : ℕ) (hin : i ≤ n) : x^(n+d) = x^n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hin
    rw [show i+k+d = (i+d)+k by omega, pow_add, ← hperiod, ← pow_add]
  let n := d * (i+1)
  have hni : i ≤ n := by
    have h := Nat.mul_le_mul_right (i+1) (show 1 ≤ d by omega)
    simpa [n] using h.trans' (show i ≤ 1 * (i+1) by omega)
  have hiter (k : ℕ) : x^(n+d*k) = x^n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hstep _ (by omega), ih]
  exact ⟨n, Nat.mul_pos hd (Nat.succ_pos _), by rw [← pow_add]; exact hiter (i+1)⟩

/-- A one-sided inverse in a finite monoid is already two-sided. -/
theorem mul_eq_one_swap_of_finite {x y : M} (h : x * y = 1) : y * x = 1 := by
  have hinj : Function.Injective (fun z : M => y * z) := by
    intro a b hab
    have hh := congrArg (fun z : M => x * z) hab
    simpa only [← mul_assoc, h, one_mul] using hh
  have hs := Finite.surjective_of_injective hinj
  obtain ⟨z, hz⟩ := hs 1
  change y * z = 1 at hz
  have hxz : x = z := by rw [← mul_one x, ← hz, ← mul_assoc, h, one_mul]
  rwa [hxz]

theorem isUnit_left_of_mul_isUnit_finite {x y : M} (h : IsUnit (x * y)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h
  let z := y * (↑u⁻¹ : M)
  have hxz : x * z = 1 := by
    dsimp [z]
    rw [← mul_assoc, ← hu, Units.mul_inv]
  exact ⟨⟨x, z, hxz, mul_eq_one_swap_of_finite hxz⟩, rfl⟩

theorem isUnit_right_of_mul_isUnit_finite {x y : M} (h : IsUnit (x * y)) : IsUnit y := by
  obtain ⟨u, hu⟩ := h
  let z := (↑u⁻¹ : M) * x
  have hzy : z * y = 1 := by
    dsimp [z]
    rw [mul_assoc, ← hu, Units.inv_mul]
  exact ⟨⟨y, z, mul_eq_one_swap_of_finite hzy, hzy⟩, rfl⟩

private theorem list_prod_nonunit {xs : List M} {x : M}
    (hx : x ∈ xs) (hn : ¬ IsUnit x) : ¬ IsUnit xs.prod := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    intro hp
    rw [List.prod_cons] at hp
    rcases List.mem_cons.mp hx with h | h
    · exact hn (h.symm ▸ isUnit_left_of_mul_isUnit_finite hp)
    · exact ih h (isUnit_right_of_mul_isUnit_finite hp)

omit [Finite M] in
private theorem prod_mem_of_prefix_and_right_closed {I : Set M}
    (hr : ∀ {x y}, x ∈ I → x*y ∈ I) (xs : List M) (n : ℕ)
    (hp : (xs.take n).prod ∈ I) : xs.prod ∈ I := by
  have he := congrArg List.prod (List.take_append_drop n xs)
  rw [List.prod_append] at he
  rw [← he]
  exact hr hp

/-- Among more nonunit contributions than elements of M, two nonempty
prefix products agree. An idempotent power of the intervening block is
not the identity, so lies in the ideal and forces the prefix into it. -/
theorem prod_mem_of_many_nonunits [Fintype M] {I : Set M}
    (hl : ∀ {x y}, y ∈ I → x*y ∈ I) (hr : ∀ {x y}, x ∈ I → x*y ∈ I)
    (hid : ∀ x : M, x*x = x → x ≠ 1 → x ∈ I)
    (xs : List M) (hn : ∀ x ∈ xs, ¬ IsUnit x)
    (hcard : Fintype.card M < xs.length) : xs.prod ∈ I := by
  classical
  let f : ℕ → M := fun i => (xs.take (i+1)).prod
  obtain ⟨i, j, hij, hj, hf⟩ := finFun_repeat f
  let u := xs.take (i+1)
  let v := (xs.take (j+1)).drop (i+1)
  have happ : u ++ v = xs.take (j+1) := by
    simpa only [u, v, List.take_take, Nat.min_eq_left (show i+1 ≤ j+1 by omega)]
      using (List.take_append_drop (i+1) (xs.take (j+1)))
  have hv : v ≠ [] := by
    have hlen : v.length = j+1-(i+1) := by
      simp only [v, List.length_drop, List.length_take, Nat.min_eq_left (show j+1 ≤ xs.length by omega)]
    intro h
    rw [h, List.length_nil] at hlen
    omega
  have hnv : ¬ IsUnit v.prod := by
    cases hv' : v with
    | nil => exact (hv hv').elim
    | cons a as =>
      have ha : a ∈ v := by simp [hv']
      exact list_prod_nonunit (List.mem_cons_self ..)
        (hn a (List.mem_of_mem_take (List.mem_of_mem_drop ha)))
  have he : u.prod * v.prod = u.prod := by
    rw [← List.prod_append, happ]
    exact hf.symm
  obtain ⟨m, hm, hmp⟩ := exists_pos_idempotent_pow v.prod
  have hne : v.prod ^ m ≠ 1 := by
    intro h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ] at h
    exact hnv (isUnit_right_of_mul_isUnit_finite (h.symm ▸ isUnit_one))
  have habs (k : ℕ) : u.prod * v.prod ^ k = u.prod := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, he]
  apply prod_mem_of_prefix_and_right_closed hr xs (i+1)
  change u.prod ∈ I
  rw [← habs m]
  exact hl (hid _ hmp hne)

/-- Pair each nonunit contribution with an arbitrary preceding local
gap and allow a final local suffix. No property of the gaps is needed. -/
theorem interleaved_prod_mem_of_many_nonunits [Fintype M] {I : Set M}
    (hl : ∀ {x y}, y ∈ I → x*y ∈ I) (hr : ∀ {x y}, x ∈ I → x*y ∈ I)
    (hid : ∀ x : M, x*x = x → x ≠ 1 → x ∈ I)
    (xs : List (M × M)) (tail : M)
    (hn : ∀ x ∈ xs, ¬ IsUnit x.2) (hcard : Fintype.card M < xs.length) :
    (xs.map (fun x => x.1*x.2)).prod * tail ∈ I := by
  apply hr
  apply prod_mem_of_many_nonunits hl hr hid
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact fun h => hn x hx (isUnit_right_of_mul_isUnit_finite h)
  · simpa only [List.length_map] using hcard

end FiniteMonoid

section Typing

variable {α : Type*} [Fintype S] [DecidableEq S]

/-- A uniform threshold expressed in the raw local monoid.
K is any two-sided ideal for which outside idempotent fibres commute;
the manuscript takes K to be the minimal ideal. -/
theorem corner_interleaved_mem_ideal (s : PosWord α →ₙ* S) (onto : Function.Surjective s)
    (K : Set S) (hl : ∀ {x y}, y ∈ K → x*y ∈ K) (hr : ∀ {x y}, x ∈ K → x*y ∈ K)
    (hF : ∀ f, f*f = f → f ∉ K → CommFibre s f) (e : S) (he : e*e = e)
    (xs : List (Corner e × Corner e)) (tail : Corner e)
    (hn : letI := Corner.monoid e he; ∀ x ∈ xs, ¬ IsUnit x.2)
    (hcard : Fintype.card S < xs.length) :
    (letI := Corner.monoid e he; ((xs.map (fun x => x.1*x.2)).prod * tail).val ∈ K) := by
  letI := Corner.monoid e he
  let I : Set (Corner e) := {x | x.val ∈ K}
  apply interleaved_prod_mem_of_many_nonunits (I := I)
  · intro x y hy
    exact hl hy
  · intro x y hx
    exact hr hx
  · intro x hx hne
    change x.val ∈ K
    by_contra hnot
    have hxx := congrArg Subtype.val hx
    have h := idempotent_eq_of_absorption s onto e x.val he hxx x.property.2
      (hF _ hxx hnot)
    exact hne (Subtype.ext h)
  · exact hn
  · exact (Corner.card_le (e := e)).trans_lt hcard

end Typing

end KuriyamaMathlib.Foundation.FixedTyping
