import KuriyamaMathlib.Foundation.WitnessedPeriods
import KuriyamaMathlib.Foundation.MinimalCorner

/-! View a positive word typing as a monoid map by adding a genuinely
fresh identity; only the empty word can have that new type. -/

namespace KuriyamaMathlib.Foundation.FixedTyping

open FreeMonoid

variable {A S : Type*} [Semigroup S]

noncomputable def typingValue (s : PosWord A →ₙ* S) (w : FreeMonoid A) : WithOne S :=
  @dite (WithOne S) (w=1) (Classical.propDecidable _) (fun _ => 1)
    (fun h => (s ⟨w,h⟩ : WithOne S))

@[simp] theorem typingValue_one (s : PosWord A →ₙ* S) : typingValue s 1 = 1 := by
  simp [typingValue]

@[simp] theorem typingValue_pos (s : PosWord A →ₙ* S) (w : PosWord A) :
    typingValue s w.val = (s w : WithOne S) := by
  simp [typingValue,w.property]

noncomputable def extendTyping (s : PosWord A →ₙ* S) : FreeMonoid A →* WithOne S where
  toFun := typingValue s
  map_one' := typingValue_one s
  map_mul' x y := by
    classical
    by_cases hx : x=1
    · simp [hx]
    by_cases hy : y=1
    · simp [hy]
    let p : PosWord A := ⟨x,hx⟩
    let q : PosWord A := ⟨y,hy⟩
    change typingValue s (p*q).val = typingValue s p.val * typingValue s q.val
    rw [typingValue_pos, typingValue_pos, typingValue_pos, map_mul s p q, WithOne.coe_mul]

@[simp] theorem extendTyping_pos (s : PosWord A →ₙ* S) (w : PosWord A) :
    extendTyping s w.val = (s w : WithOne S) := typingValue_pos s w

def PositiveWordSubst (L : Set (FreeMonoid A)) (s : PosWord A →ₙ* S) : Prop :=
  ∀ {x y}, s x = s y → (∃ l r, l*x.val*r ∈ L ∧ l*y.val*r ∈ L) → WordDist L x.val y.val

theorem wordSubst_extendTyping {L : Set (FreeMonoid A)} {s : PosWord A →ₙ* S}
    (h : PositiveWordSubst L s) : WordSubst L (extendTyping s) := by
  intro x y ht hw
  by_cases hx : x=1
  · by_cases hy : y=1
    · rw [hx,hy]
      exact WordDist.refl 1
    · change extendTyping s x = extendTyping s (⟨y,hy⟩ : PosWord A).val at ht
      rw [hx, map_one, extendTyping_pos] at ht
      exact (WithOne.one_ne_coe ht).elim
  · by_cases hy : y=1
    · change extendTyping s (⟨x,hx⟩ : PosWord A).val = extendTyping s y at ht
      rw [hy, map_one, extendTyping_pos] at ht
      exact (WithOne.coe_ne_one ht).elim
    · change extendTyping s (⟨x,hx⟩ : PosWord A).val =
        extendTyping s (⟨y,hy⟩ : PosWord A).val at ht
      rw [extendTyping_pos, extendTyping_pos] at ht
      exact h (Option.some.inj ht) hw

end KuriyamaMathlib.Foundation.FixedTyping
