import P11.LocalCorner

/-! The fixed-size block and guarded-nonunit steps in §7.2. Literal
commutativity is applied to positive words only. -/

namespace P11.FixedTyping

open FreeMonoid

variable {α S : Type*} [Semigroup S]

private theorem length_power (u : FreeMonoid α) (n : ℕ) : (u^n).length = u.length*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, length_mul, ih, Nat.mul_succ]

/-- No primitive-root algorithm is needed for the aligned-block claim.
Every commuting word of length k times the length of the given
positive name is literally the kth power of that name. -/
theorem aligned_power_of_commute (a : PosWord α) (w : FreeMonoid α)
    (hc : a.val*w = w*a.val) (k : ℕ) (hk : w.length = a.val.length*k) :
    w = a.val^k := by
  obtain ⟨r,m,n,hm,hn⟩ := commute_common_power _ _ hc
  have hr : r.length ≠ 0 := by
    intro h
    have hr := length_eq_zero.mp h
    exact a.property (by rw [hm, hr, one_pow])
  have hl := hk
  rw [hn, hm, length_power, length_power, Nat.mul_assoc] at hl
  have hmn : n = m*k := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) hl
  rw [hn, hm, ← pow_mul, hmn]

theorem aligned_power_in_fibre (s : PosWord α →ₙ* S) {e : S}
    (hcomm : CommFibre s e) {a w : PosWord α} (ha : s a = e) (hw : s w = e)
    (k : ℕ) (hk : w.val.length = a.val.length*k) : w.val = a.val^k :=
  aligned_power_of_commute a w.val (hcomm a w ha hw) k hk

/-- In particular, at most one block of a given length names e. -/
theorem eq_of_same_length_in_fibre (s : PosWord α →ₙ* S) {e : S}
    (hcomm : CommFibre s e) {a w : PosWord α} (ha : s a = e) (hw : s w = e)
    (hk : w.val.length = a.val.length) : w = a := by
  apply Subtype.ext
  simpa using aligned_power_in_fibre s hcomm ha hw 1 (by simpa using hk)

def letter (a : α) : PosWord α :=
  ⟨FreeMonoid.of a, by intro h; cases congrArg FreeMonoid.toList h⟩

@[simp] theorem letter_toList (a : α) : (letter a).val.toList = [a] := rfl

private theorem list_singleton_commute_forces {a : α} {xs : List α}
    (h : [a] ++ xs = xs ++ [a]) : ∀ b ∈ xs, b = a := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    have hs : a :: c :: xs = c :: (xs ++ [a]) := h
    obtain ⟨hc, ht⟩ := List.cons.inj hs
    subst c
    intro b hb
    rcases List.mem_cons.mp hb with hb | hb
    · exact hb
    · exact ih ht b hb

theorem only_letter_in_fibre (s : PosWord α →ₙ* S) {e : S}
    (hcomm : CommFibre s e) {a : α} (ha : s (letter a) = e)
    {w : PosWord α} (hw : s w = e) : ∀ b ∈ w.val.toList, b = a := by
  have hh := congrArg FreeMonoid.toList (hcomm (letter a) w ha hw)
  simp only [toList_mul, letter_toList] at hh
  exact list_singleton_commute_forces hh

private theorem mem_powSucc (w : PosWord α) {b : α} (hb : b ∈ w.val.toList) (n : ℕ) :
    b ∈ (PosWord.powSucc w n).val.toList := by
  induction n with
  | zero => exact hb
  | succ n ih => exact List.mem_append_left _ ih

/-- Pull back commutativity from raw words along an injective fixed
block expansion compatible with the two positive typings. -/
theorem commFibre_of_injective_expansion {β : Type*}
    (raw : PosWord α →ₙ* S) (blk : PosWord β →ₙ* S)
    (expand : FreeMonoid β →* FreeMonoid α) (hinj : Function.Injective expand)
    (hmap : ∀ w : PosWord β, raw ⟨expand w.val, fun h =>
      w.property (hinj (h.trans (map_one expand).symm))⟩ = blk w)
    {e : S} (hcomm : CommFibre raw e) : CommFibre blk e := by
  intro x y hx hy
  let xp : PosWord α := ⟨expand x.val, fun h => x.property (hinj (h.trans (map_one expand).symm))⟩
  let yp : PosWord α := ⟨expand y.val, fun h => y.property (hinj (h.trans (map_one expand).symm))⟩
  apply hinj
  simpa only [map_mul] using hcomm xp yp ((hmap x).trans hx) ((hmap y).trans hy)

section Nonunit

variable [Finite S]

def guardedValue (s : PosWord α →ₙ* S) {e : S} (he : e*e=e) (x : PosWord α) :
    Corner e := Corner.sandwich he (s x)

omit [Finite S] in
private theorem map_powSucc_corner {e : S} (he : e*e=e) (s : PosWord α →ₙ* S)
    (w : PosWord α) (x : Corner e) (hx : x.val = s w) (n : ℕ) :
    letI := Corner.monoid e he; s (PosWord.powSucc w n) = (x^(n+1)).val := by
  letI := Corner.monoid e he
  induction n with
  | zero => simpa [PosWord.powSucc] using hx.symm
  | succ n ih =>
    rw [PosWord.powSucc, map_mul, ih]
    rw [show x^(n+1+1) = x^(n+1)*x from pow_succ _ _, Corner.val_mul he, hx]

/-- A guard a x a containing another letter is a nonunit in the
corner at s(a). Otherwise a positive power would name the identity
of the corner and still contain that other letter. -/
theorem guardedValue_nonunit (s : PosWord α →ₙ* S) {e : S} (he : e*e=e)
    (hcomm : CommFibre s e) {a : α} (ha : s (letter a) = e)
    (x : PosWord α) (hn : ∃ b ∈ x.val.toList, b ≠ a) :
    letI := Corner.monoid e he; ¬ IsUnit (guardedValue s he x) := by
  letI := Corner.monoid e he
  let w := (letter a * x) * letter a
  have hval : (guardedValue s he x).val = s w := by
    simp only [guardedValue, Corner.val_sandwich, w, map_mul, ha]
  rintro ⟨u, hu⟩
  letI : Finite (Corner e)ˣ := Finite.of_injective (fun u : (Corner e)ˣ => (u : Corner e)) (fun _ _ h => Units.ext h)
  obtain ⟨m, hm, hp⟩ := (isOfFinOrder_of_finite u).exists_pow_eq_one
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hpow : (guardedValue s he x)^(n+1) = 1 := by
    rw [← hu]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      (congrArg (fun z : (Corner e)ˣ => (z : Corner e)) hp)
  have hw : s (PosWord.powSucc w n) = e :=
    (map_powSucc_corner he s w (guardedValue s he x) hval n).trans
      ((congrArg Subtype.val hpow).trans (Corner.val_one he))
  obtain ⟨b, hb, hne⟩ := hn
  have hb' : b ∈ w.val.toList := by
    simp only [w, PosWord.val_mul, toList_mul, letter_toList, List.singleton_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
  exact hne (only_letter_in_fibre s hcomm ha hw b (mem_powSucc w hb' n))

end Nonunit

end P11.FixedTyping
