import KuriyamaMathlib.Foundation.MinimalCorner

/-! The intrinsic criterion for transient idempotents. The corner
is represented by the elements fixed on both sides, and "is a
group" is expressed by every element being a unit. -/

namespace KuriyamaMathlib.Foundation.FixedTyping

variable {S : Type*} [Semigroup S]

/-- The order on idempotents used here is two-sided absorption. -/
def ProperBelow (e f : S) : Prop :=
  f * f = f ∧ f ≠ e ∧ e * f = f ∧ f * e = f

/-- Multiplying on either side of a proper lower idempotent cannot
recover the upper idempotent, including when either side is empty. -/
theorem no_return_through_proper_idempotent [Finite S] {e f : S}
    (he : e * e = e) (hf : ProperBelow e f) (p q : WithOne S) :
    p * (f : WithOne S) * q ≠ (e : WithOne S) := by
  letI := Corner.monoid e he
  obtain ⟨hff, hne, hlf, hrf⟩ := hf
  let v : Corner e := ⟨f, hlf, hrf⟩
  intro h
  have hv : v * v = v := Subtype.ext hff
  have hfac : Corner.cap he p * v * Corner.cap he q = 1 := by
    apply Subtype.ext
    apply Option.some.inj
    change (((Corner.cap he p * v * Corner.cap he q).val : S) : WithOne S)
      = (e : WithOne S)
    simp only [Corner.val_mul he, WithOne.coe_mul, Corner.coe_cap]
    have hl : (e : WithOne S) * (v.val : WithOne S) = v.val := by
      rw [← WithOne.coe_mul, v.property.1]
    have hr : (v.val : WithOne S) * (e : WithOne S) = v.val := by
      rw [← WithOne.coe_mul, v.property.2]
    calc
      _ = (e : WithOne S) * p * ((e : WithOne S) * v.val * (e : WithOne S)) *
            q * (e : WithOne S) := by simp only [mul_assoc]
      _ = (e : WithOne S) * (p * (f : WithOne S) * q) * (e : WithOne S) := by
        rw [hl, hr]
        simp only [v, mul_assoc]
      _ = (e : WithOne S) := by rw [h, ← WithOne.coe_mul, he, ← WithOne.coe_mul, he]
  have hu : IsUnit (Corner.cap he p * v * Corner.cap he q) := hfac.symm ▸ isUnit_one
  obtain ⟨u, hu⟩ := isUnit_right_of_mul_isUnit_finite (isUnit_left_of_mul_isUnit_finite hu)
  have hcancel : v = 1 := by
    rw [← hu] at hv ⊢
    have hc := congrArg (fun x : Corner e => (↑u⁻¹ : Corner e) * x) hv
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hc
  exact hne (congrArg Subtype.val hcancel)

/-- A transient idempotent has a proper lower idempotent in the minimal
ideal. Take a positive idempotent power inside its finite corner. -/
theorem MinimalIdeal.exists_proper_idempotent [Finite S]
    (K : MinimalIdeal S) {e : S} (he : e * e = e) (ht : e ∉ K.carrier) :
    ∃ f ∈ K.carrier, ProperBelow e f := by
  letI := Corner.monoid e he
  obtain ⟨x, hx⟩ := K.nonempty
  let v := Corner.sandwich he x
  have hv : v.val ∈ K.carrier := K.mul_mem_right (K.mul_mem_left hx)
  obtain ⟨n, hn, hi⟩ := exists_pos_idempotent_pow v
  have hm (m : ℕ) : (v ^ (m + 1)).val ∈ K.carrier := by
    rw [pow_succ, Corner.val_mul he]
    exact K.mul_mem_left hv
  have hn' : (v ^ n).val ∈ K.carrier := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hm m
  refine ⟨(v ^ n).val, hn', congrArg Subtype.val hi, ?_, (v ^ n).property.1,
    (v ^ n).property.2⟩
  exact fun h => ht (h ▸ hn')

/-- The four equivalent assertions, and the no-return clause,
of the current manuscript's transient-idempotent lemma. -/
theorem MinimalIdeal.transient_idempotent [Finite S] (K : MinimalIdeal S)
    {e : S} (he : e * e = e) :
    (e ∉ K.carrier ↔ ∃ f, ProperBelow e f) ∧
    (e ∉ K.carrier ↔ ¬ (letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x)) ∧
    (e ∉ K.carrier ↔ ∃ f ∈ K.carrier, ProperBelow e f) ∧
    (∀ f, ProperBelow e f → ∀ p q : WithOne S,
      p * (f : WithOne S) * q ≠ (e : WithOne S)) := by
  have hout : (∃ f, ProperBelow e f) → e ∉ K.carrier := by
    rintro ⟨f, hf⟩ h
    obtain ⟨p, q, hfac⟩ := K.mem_principal f h
    exact no_return_through_proper_idempotent he hf p q hfac.symm
  exact ⟨⟨fun h => let ⟨f, _, hf⟩ := K.exists_proper_idempotent he h; ⟨f, hf⟩, hout⟩,
    (K.allUnits_corner_iff he).not.symm, ⟨K.exists_proper_idempotent he,
      fun ⟨f, _, hf⟩ => hout ⟨f, hf⟩⟩,
    fun _ hf => no_return_through_proper_idempotent he hf⟩

end KuriyamaMathlib.Foundation.FixedTyping
