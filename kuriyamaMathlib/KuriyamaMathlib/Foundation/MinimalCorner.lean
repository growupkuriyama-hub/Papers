import KuriyamaMathlib.Foundation.LocalCorner

/-! Minimal-ideal corners and the raw-product version of the neutral gap
argument. The local group is derived from the least-ideal property,
not assumed to extend to the ambient semigroup. -/

namespace KuriyamaMathlib.Foundation.FixedTyping

variable {S : Type*} [Semigroup S]

/-- The minimal ideal, specified by its intrinsic least-ideal property. -/
structure MinimalIdeal (S : Type*) [Semigroup S] where
  carrier : Set S
  nonempty : carrier.Nonempty
  mul_mem_left : ∀ {x y}, y ∈ carrier → x*y ∈ carrier
  mul_mem_right : ∀ {x y}, x ∈ carrier → x*y ∈ carrier
  least : ∀ I : Set S, I.Nonempty →
    (∀ {x y}, y ∈ I → x*y ∈ I) → (∀ {x y}, x ∈ I → x*y ∈ I) → carrier ⊆ I

namespace MinimalIdeal

/-- In a finite nonempty semigroup, choose a two-sided ideal of
minimum positive cardinality. Its intersection with each nonempty
ideal is nonempty, witnessed by a product of two elements. -/
theorem exists_of_finite [Finite S] [Nonempty S] : Nonempty (MinimalIdeal S) := by
  classical
  letI := Fintype.ofFinite S
  let P (n : ℕ) := ∃ I : Finset S, I.card = n ∧ I.Nonempty ∧
    (∀ {x y : S}, y ∈ I → x*y ∈ I) ∧ (∀ {x y : S}, x ∈ I → x*y ∈ I)
  have hn : ∃ n, P n := ⟨Fintype.card S, Finset.univ, Finset.card_univ,
    Finset.univ_nonempty, fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
  obtain ⟨I,hcard,hI,hleft,hright⟩ := Nat.find_spec hn
  refine ⟨⟨I, ?_, hleft, hright, ?_⟩⟩
  · obtain ⟨x,hx⟩ := hI
    exact ⟨x,hx⟩
  · intro J hJ hl hr
    let Y := I.filter (fun x => x ∈ J)
    have hYn : Y.Nonempty := by
      obtain ⟨x,hx⟩ := hI
      obtain ⟨y,hy⟩ := hJ
      exact ⟨x*y,Finset.mem_filter.mpr ⟨hright hx,hl hy⟩⟩
    have hY : P Y.card := by
      refine ⟨Y,rfl,hYn,?_,?_⟩
      · intro a b hb
        obtain ⟨hbI,hbJ⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hleft hbI,hl hbJ⟩
      · intro a b ha
        obtain ⟨haI,haJ⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hright haI,hr haJ⟩
    have hle : I.card ≤ Y.card := hcard.trans_le (Nat.find_min' hn hY)
    have hy_eq : Y = I := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hle
    intro z hz
    have hzy : z ∈ Y := hy_eq.symm ▸ hz
    exact (Finset.mem_filter.mp hzy).2

end MinimalIdeal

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

/-- The local group's cardinality is exactly the size of the
corner, so the interval length condition can use either. -/
theorem card_units_corner (K : MinimalIdeal S) [Finite S] {e : S}
    (he : e*e=e) (hk : e ∈ K.carrier) :
    letI := Corner.monoid e he; Nat.card (Corner e)ˣ = Nat.card (Corner e) := by
  letI := Corner.monoid e he
  exact Nat.card_congr (Equiv.ofBijective (fun u : (Corner e)ˣ => (u : Corner e))
    ⟨Units.ext, fun x => K.isUnit_corner he hk x⟩)

end MinimalIdeal

end KuriyamaMathlib.Foundation.FixedTyping
