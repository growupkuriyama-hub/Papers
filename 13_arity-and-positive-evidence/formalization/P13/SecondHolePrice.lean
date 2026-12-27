import P13.TupleContext
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.FreeMonoid.Count

/-! Proposition 8.2 in the edition of 28 December 2026.

(a) No typing by a finite semigroup admits, under the two-hole condition,
a language whose words in a⁺#a⁺ are exactly the words aⁿ#aⁿ.
(b) The language of all aⁿ#aⁿ satisfies the one-hole condition for every typing.
(c) The words with equally many a, b and c satisfy the condition for every
number of holes and every typing. -/
namespace P13.SecondHole

open P11.FixedTyping TupleContext

variable {A S : Type*} [Semigroup S]

/-! ### Part (a) -/

/-- The word aⁿ⁺¹ as a nonempty word. -/
def pow (a : A) (n : ℕ) : PosWord A :=
  ⟨FreeMonoid.of a ^ (n+1), by
    intro h
    have := congrArg FreeMonoid.length h
    simp [pow_succ, FreeMonoid.length_mul] at this⟩

theorem pow_add_succ (a : A) (m n : ℕ) : pow a (m+n+1) = pow a m * pow a n := by
  apply Subtype.ext
  change FreeMonoid.of a ^ (m+n+1+1) = FreeMonoid.of a ^ (m+1) * FreeMonoid.of a ^ (n+1)
  rw [← pow_add]
  congr 1
  omega

theorem shift_type (s : PosWord A →ₙ* S) (a : A) {p q : ℕ} (h : s (pow a p) = s (pow a q))
    (k : ℕ) : s (pow a (p+k)) = s (pow a (q+k)) := by
  cases k with
  | zero => exact h
  | succ k =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, pow_add_succ, pow_add_succ, map_mul, map_mul, h]

/-- Proposition 8.2(a). -/
theorem no_typing [Finite S] (s : PosWord A →ₙ* S) {a c : A} (L : Set (Word A))
    (hL : ∀ m n : ℕ, FreeMonoid.of a ^ (m+1) * FreeMonoid.of c * FreeMonoid.of a ^ (n+1) ∈ L ↔
      m = n) :
    ¬SubAt s L 2 := by
  rw [subAt_two_iff]
  intro h
  obtain ⟨p, q, hne, hpq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => s (pow a n))
  wlog hlt : p < q generalizing p q
  · exact this q p hne.symm hpq.symm (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q-p, by omega⟩
  have hd : 0 < d := by omega
  have h1 : s (pow a p) = s (pow a (p+d)) := hpq
  have h2 : s (pow a (p+d+d)) = s (pow a (p+d)) := (shift_type s a hpq d).symm
  let N := (p+1) + 1 + (p+d+d+1)
  have hw (i j : ℕ) (hij : (i+1) + 1 + (j+1) = N) :
      (1 : Word A) * FreeMonoid.of a ^ (i+1) * FreeMonoid.of a * FreeMonoid.of a ^ (j+1) *
        (FreeMonoid.of c * FreeMonoid.of a ^ N) ∈ L := by
    have he : (1 : Word A) * FreeMonoid.of a ^ (i+1) * FreeMonoid.of a * FreeMonoid.of a ^ (j+1) =
        FreeMonoid.of a ^ N := by
      rw [one_mul, ← pow_succ, ← pow_add, hij]
    rw [he, ← mul_assoc]
    have := (hL (N-1) (N-1)).mpr rfl
    rwa [show N-1+1 = N by omega] at this
  have key := h (x₁ := pow a p) (x₂ := pow a (p+d+d)) (y₁ := pow a (p+d)) (y₂ := pow a (p+d))
    h1 h2 ⟨⟨1, ⟨FreeMonoid.of a, FreeMonoid.of_ne_one a⟩,
      FreeMonoid.of c * FreeMonoid.of a ^ N⟩, hw p (p+d+d) rfl, hw (p+d) (p+d) (by omega)⟩
  have h3 := key ⟨1, ⟨FreeMonoid.of c, FreeMonoid.of_ne_one c⟩, 1⟩
  have hl : (1 : Word A) * FreeMonoid.of a ^ (p+1) * FreeMonoid.of c *
      FreeMonoid.of a ^ (p+d+d+1) * 1 ∈ L ↔ p = p+d+d := by
    rw [one_mul, mul_one]; exact hL _ _
  have hr : (1 : Word A) * FreeMonoid.of a ^ (p+d+1) * FreeMonoid.of c *
      FreeMonoid.of a ^ (p+d+1) * 1 ∈ L ↔ p+d = p+d := by
    rw [one_mul, mul_one]; exact hL _ _
  have := hl.mp (h3.mpr (hr.mpr rfl))
  omega

/-! ### Part (b) -/

/-- All words aⁿ#aⁿ, n ≥ 0. -/
def twin (a c : A) : Set (Word A) :=
  {w | ∃ n : ℕ, w.toList = List.replicate n a ++ c :: List.replicate n a}

theorem split_unique {a c : A} (hac : a ≠ c) {n m : ℕ} {u v : List A}
    (h : List.replicate n a ++ c :: List.replicate m a = u ++ c :: v) :
    u = List.replicate n a ∧ v = List.replicate m a := by
  have hn (k : ℕ) : c ∉ List.replicate k a := fun h => hac (List.eq_of_mem_replicate h).symm
  have := (List.append_cons_inj_of_not_mem (hn n) (hn m)).mp h
  exact ⟨this.1.symm, this.2.2.symm⟩

theorem twin_exchange {a c : A} (hac : a ≠ c) {u v u' v' x y : List A} {n m l : ℕ}
    (hx : u ++ x ++ v = List.replicate n a ++ c :: List.replicate n a)
    (hy : u ++ y ++ v = List.replicate m a ++ c :: List.replicate m a)
    (hx' : u' ++ x ++ v' = List.replicate l a ++ c :: List.replicate l a) :
    ∃ k, u' ++ y ++ v' = List.replicate k a ++ c :: List.replicate k a := by
  have hc : c ∈ u ++ x ++ v := by rw [hx]; simp
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hc
      have h1 := (split_unique hac (u := u₁) (v := u₂ ++ x ++ v) (by rw [← hx]; simp)).1
      have h2 := (split_unique hac (u := u₁) (v := u₂ ++ y ++ v) (by rw [← hy]; simp)).1
      have hnm : n = m := by simpa using congrArg List.length (h1.symm.trans h2)
      subst hnm
      have : x = y := by
        have := hx.trans hy.symm
        simpa using this
      exact ⟨l, this ▸ hx'⟩
    · obtain ⟨x₁, x₂, rfl⟩ := List.append_of_mem hc
      have h1 := split_unique hac (u := u ++ x₁) (v := x₂ ++ v) (by rw [← hx]; simp)
      have h3 := split_unique hac (u := u' ++ x₁) (v := x₂ ++ v') (by rw [← hx']; simp)
      have hu : c ∉ u := fun h => hac
        (List.eq_of_mem_replicate (h1.1 ▸ List.mem_append_left _ h)).symm
      have hv : c ∉ v := fun h => hac
        (List.eq_of_mem_replicate (h1.2 ▸ List.mem_append_right _ h)).symm
      have hcy : c ∈ y := by
        have : c ∈ u ++ y ++ v := by rw [hy]; simp
        simpa [hu, hv] using this
      obtain ⟨y₁, y₂, rfl⟩ := List.append_of_mem hcy
      have h2 := split_unique hac (u := u ++ y₁) (v := y₂ ++ v) (by rw [← hy]; simp)
      have a1 := congrArg List.length h1.1
      have a2 := congrArg List.length h1.2
      have b1 := congrArg List.length h2.1
      have b2 := congrArg List.length h2.2
      have c1 := congrArg List.length h3.1
      have c2 := congrArg List.length h3.2
      simp only [List.length_append, List.length_replicate] at a1 a2 b1 b2 c1 c2
      have e1 : u' ++ y₁ = List.replicate (u'.length + y₁.length) a := by
        refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
        rcases List.mem_append.mp hb with hb | hb
        · exact List.eq_of_mem_replicate (h3.1 ▸ List.mem_append_left _ hb)
        · exact List.eq_of_mem_replicate (h2.1 ▸ List.mem_append_right _ hb)
      have e2 : y₂ ++ v' = List.replicate (u'.length + y₁.length) a := by
        refine List.eq_replicate_iff.mpr ⟨by simp only [List.length_append]; omega, fun b hb => ?_⟩
        rcases List.mem_append.mp hb with hb | hb
        · exact List.eq_of_mem_replicate (h2.2 ▸ List.mem_append_left _ hb)
        · exact List.eq_of_mem_replicate (h3.2 ▸ List.mem_append_right _ hb)
      refine ⟨u'.length + y₁.length, ?_⟩
      calc u' ++ (y₁ ++ c :: y₂) ++ v' = (u' ++ y₁) ++ c :: (y₂ ++ v') := by simp
        _ = _ := by rw [e1, e2]
  · obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem hc
    have h1 := (split_unique hac (u := u ++ x ++ v₁) (v := v₂) (by rw [← hx]; simp)).2
    have h2 := (split_unique hac (u := u ++ y ++ v₁) (v := v₂) (by rw [← hy]; simp)).2
    have hnm : n = m := by simpa using congrArg List.length (h1.symm.trans h2)
    subst hnm
    have : x = y := by
      have := hx.trans hy.symm
      simpa using this
    exact ⟨l, this ▸ hx'⟩

/-- Proposition 8.2(b). -/
theorem twin_one_hole (s : PosWord A →ₙ* S) {a c : A} (hac : a ≠ c) :
    SubAt s (twin a c) 1 := by
  rw [subAt_one_iff]
  intro x y _ h
  obtain ⟨l, r, ⟨n, hx⟩, ⟨m, hy⟩⟩ := h
  intro l' r'
  constructor
  · rintro ⟨k, hk⟩
    exact twin_exchange (u := l.toList) (v := r.toList) (u' := l'.toList) (v' := r'.toList)
      (x := x.val.toList) (y := y.val.toList) hac hx hy hk
  · rintro ⟨k, hk⟩
    exact twin_exchange (u := l.toList) (v := r.toList) (u' := l'.toList) (v' := r'.toList)
      (x := y.val.toList) (y := x.val.toList) hac hy hx hk

/-- The language of part (b) fails the two-hole condition for every finite typing. -/
theorem twin_no_typing [Finite S] (s : PosWord A →ₙ* S) {a c : A} (hac : a ≠ c) :
    ¬SubAt s (twin a c) 2 := by
  apply no_typing s (a := a) (c := c)
  intro m n
  have hl (k : ℕ) : (FreeMonoid.of a ^ k).toList = List.replicate k a := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, FreeMonoid.toList_mul, ih, List.replicate_succ']; rfl
  have hw : (FreeMonoid.of a ^ (m+1) * FreeMonoid.of c * FreeMonoid.of a ^ (n+1)).toList =
      List.replicate (m+1) a ++ c :: List.replicate (n+1) a := by
    simp only [FreeMonoid.toList_mul, hl, FreeMonoid.toList_of]
    simp
  constructor
  · rintro ⟨k, hk⟩
    rw [hw] at hk
    have := split_unique hac hk
    have h1 := congrArg List.length this.1
    have h2 := congrArg List.length this.2
    simp at h1 h2
    omega
  · rintro rfl
    exact ⟨m+1, hw⟩

/-! ### Part (c) -/

/-- In a commutative image a context contributes a factor that does not depend on the filling. -/
theorem image_fill {M : Type*} [CommMonoid M] (f : Word A →* M) {d : ℕ} (E : TupleContext A d) :
    ∃ z : M, ∀ x : Tuple A d, f (E.fill x) = z * ∏ i, f (x i).val := by
  refine ⟨f E.left * (∏ i : Fin d, f (if h : i.val < d-1 then (E.gaps ⟨i.val,h⟩).val else 1)) *
    f E.right, fun x => ?_⟩
  simp only [fill, map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp_def,
    Finset.prod_mul_distrib]
  ac_rfl

/-- Words with equally many a, b and c. -/
def mix [DecidableEq A] (a b c : A) : Set (Word A) :=
  {w | FreeMonoid.count a w = FreeMonoid.count b w ∧ FreeMonoid.count b w = FreeMonoid.count c w}

/-- Proposition 8.2(c), for every number of holes. -/
theorem mix_every_typing [DecidableEq A] (s : PosWord A →ₙ* S) (a b c : A) (d : ℕ) :
    SubAt s (mix a b c) d := by
  intro x y ht hs
  refine ⟨ht, Set.ext fun F => ?_⟩
  obtain ⟨E, hx, hy⟩ := hs
  have key (p q : A) (hx : FreeMonoid.count p (E.fill x) = FreeMonoid.count q (E.fill x))
      (hy : FreeMonoid.count p (E.fill y) = FreeMonoid.count q (E.fill y)) :
      FreeMonoid.count p (F.fill x) = FreeMonoid.count q (F.fill x) ↔
        FreeMonoid.count p (F.fill y) = FreeMonoid.count q (F.fill y) := by
    obtain ⟨z₁, h₁⟩ := image_fill (FreeMonoid.count p) E
    obtain ⟨z₂, h₂⟩ := image_fill (FreeMonoid.count q) E
    obtain ⟨z₃, h₃⟩ := image_fill (FreeMonoid.count p) F
    obtain ⟨z₄, h₄⟩ := image_fill (FreeMonoid.count q) F
    rw [h₁, h₂] at hx hy
    rw [h₃, h₄, h₃, h₄]
    generalize (∏ i, FreeMonoid.count p (x i).val) = X₁ at *
    generalize (∏ i, FreeMonoid.count q (x i).val) = X₂ at *
    generalize (∏ i, FreeMonoid.count p (y i).val) = Y₁ at *
    generalize (∏ i, FreeMonoid.count q (y i).val) = Y₂ at *
    have hx : z₁.toAdd + X₁.toAdd = z₂.toAdd + X₂.toAdd := congrArg Multiplicative.toAdd hx
    have hy : z₁.toAdd + Y₁.toAdd = z₂.toAdd + Y₂.toAdd := congrArg Multiplicative.toAdd hy
    change z₃.toAdd + X₁.toAdd = z₄.toAdd + X₂.toAdd ↔ z₃.toAdd + Y₁.toAdd = z₄.toAdd + Y₂.toAdd
    omega
  exact and_congr (key a b hx.1 hy.1) (key b c hx.2 hy.2)

end P13.SecondHole
