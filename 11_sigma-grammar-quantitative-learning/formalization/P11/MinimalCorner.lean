import P11.LocalCorner

/-! Minimal-ideal corners and the raw-product version of the neutral gap
argument. The local group is derived from the least-ideal property,
not assumed to extend to the ambient semigroup. -/

namespace P11.FixedTyping

variable {S : Type*} [Semigroup S]

/-- The minimal ideal, specified by its intrinsic least-ideal property. -/
structure MinimalIdeal (S : Type*) [Semigroup S] where
  carrier : Set S
  nonempty : carrier.Nonempty
  mul_mem_left : ∀ {x y}, y ∈ carrier → x*y ∈ carrier
  mul_mem_right : ∀ {x y}, x ∈ carrier → x*y ∈ carrier
  least : ∀ I : Set S, I.Nonempty →
    (∀ {x y}, y ∈ I → x*y ∈ I) → (∀ {x y}, x ∈ I → x*y ∈ I) → carrier ⊆ I

namespace Corner

variable {e : S}

/-- Empty gap is mapped to the idempotent identity of the corner. -/
def cap (he : e*e=e) (u : WithOne S) : Corner e :=
  letI := monoid e he
  WithOne.recOneCoe 1 (sandwich he) u

theorem coe_cap (he : e*e=e) (u : WithOne S) :
    ((cap he u).val : WithOne S) = (e : WithOne S) * u * (e : WithOne S) := by
  induction u using WithOne.recOneCoe with
  | one =>
    change (e : WithOne S) = (e : WithOne S) * 1 * (e : WithOne S)
    rw [mul_one, ← WithOne.coe_mul, he]
  | coe y => rfl

end Corner

namespace MinimalIdeal

theorem mem_principal (K : MinimalIdeal S) (x : S) {e : S} (he : e ∈ K.carrier) :
    ∃ a b : WithOne S, (e : WithOne S) = a * (x : WithOne S) * b := by
  let I : Set S := {z | ∃ a b : WithOne S, (z : WithOne S) = a * (x : WithOne S) * b}
  have hn : I.Nonempty := ⟨x, 1, 1, by simp⟩
  have hl : ∀ {u v : S}, v ∈ I → u*v ∈ I := by
    rintro u v ⟨a,b,h⟩
    exact ⟨(u : WithOne S)*a, b, by rw [WithOne.coe_mul, h]; simp only [mul_assoc]⟩
  have hr : ∀ {u v : S}, u ∈ I → u*v ∈ I := by
    rintro u v ⟨a,b,h⟩
    exact ⟨a, b*(v : WithOne S), by rw [WithOne.coe_mul, h, mul_assoc]⟩
  exact K.least I hn hl hr he

/-- An idempotent in the minimal ideal has an all-unit corner. The
proof factors its identity through any element of that corner. -/
theorem isUnit_corner [Finite S] (K : MinimalIdeal S) {e : S}
    (he : e*e = e) (hk : e ∈ K.carrier) (x : Corner e) :
    letI := Corner.monoid e he; IsUnit x := by
  letI := Corner.monoid e he
  obtain ⟨a,b,hab⟩ := K.mem_principal x.val hk
  let cap := Corner.cap he
  have hfac : (cap a * x) * cap b = 1 := by
    apply Subtype.ext
    apply Option.some.inj
    change ((((cap a * x) * cap b).val : S) : WithOne S) = (e : WithOne S)
    simp only [Corner.val_mul he, WithOne.coe_mul, cap, Corner.coe_cap]
    have hl : (e : WithOne S) * (x.val : WithOne S) = x.val := by
      rw [← WithOne.coe_mul, x.property.1]
    have hr : (x.val : WithOne S) * (e : WithOne S) = x.val := by
      rw [← WithOne.coe_mul, x.property.2]
    calc
      (_ : WithOne S) =
          (e : WithOne S) * a * ((e : WithOne S) * x.val * (e : WithOne S)) * b * (e : WithOne S) := by
        simp only [mul_assoc]
      _ = (e : WithOne S) * (a * x.val * b) * (e : WithOne S) := by
        rw [hl, hr]
        simp only [mul_assoc]
      _ = (e : WithOne S) := by rw [← hab, ← WithOne.coe_mul, he, ← WithOne.coe_mul, he]
  have hu : IsUnit ((cap a * x) * cap b) := hfac.symm ▸ isUnit_one
  exact isUnit_right_of_mul_isUnit_finite (isUnit_left_of_mul_isUnit_finite hu)

/-- The corner at e has only units exactly when e belongs to the
minimal ideal. At an outside idempotent, a sandwiched ideal element
is an explicit nonunit. -/
theorem allUnits_corner_iff [Finite S] (K : MinimalIdeal S) {e : S}
    (he : e*e = e) :
    (letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x) ↔ e ∈ K.carrier := by
  letI := Corner.monoid e he
  refine ⟨?_, fun h x => K.isUnit_corner he h x⟩
  intro hall
  obtain ⟨z, hz⟩ := K.nonempty
  let y := Corner.sandwich he z
  have hy : y.val ∈ K.carrier := K.mul_mem_right (K.mul_mem_left hz)
  obtain ⟨u, hu⟩ := hall y
  have heq : (↑u⁻¹ : Corner e) * y = 1 := by rw [← hu, Units.inv_mul]
  have hm : ((↑u⁻¹ : Corner e) * y).val ∈ K.carrier := K.mul_mem_left hy
  simpa only [heq, Corner.val_one he] using hm

end MinimalIdeal

end P11.FixedTyping
