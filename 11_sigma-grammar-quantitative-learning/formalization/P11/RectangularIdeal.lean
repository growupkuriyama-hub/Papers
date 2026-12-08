import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Set.Function

/-! The group-coordinate extension in the algebraic reduction of
Theorem 7.1. A rectangular group need only be a nonempty two-sided
ideal, not necessarily a minimal ideal or a finite one, for this step. -/

namespace P11.FixedTyping

structure RectangularIdeal (S I H J : Type*) [Semigroup S] [Group H] where
  embed : I × H × J → S
  injective : Function.Injective embed
  mul_embed : ∀ a b, embed a * embed b = embed (a.1, a.2.1 * b.2.1, b.2.2)
  left_closed : ∀ (x : S) (a : I × H × J), x * embed a ∈ Set.range embed
  right_closed : ∀ (a : I × H × J) (x : S), embed a * x ∈ Set.range embed

namespace RectangularIdeal

variable {S I H J : Type*} [Semigroup S] [Group H] (R : RectangularIdeal S I H J)

/-- Read the group coordinate on the ideal. Its arbitrary default is not
used by the extension, which only reads coordinates of sandwiches. -/
noncomputable def coord (x : S) : H := by
  classical
  exact if h : x ∈ Set.range R.embed then (Classical.choose h).2.1 else 1

@[simp] theorem coord_embed (a : I × H × J) : R.coord (R.embed a) = a.2.1 := by
  classical
  unfold coord
  let h : R.embed a ∈ Set.range R.embed := ⟨a, rfl⟩
  rw [dif_pos h]
  exact congrArg (fun z : I × H × J => z.2.1) (R.injective (Classical.choose_spec h))

theorem coord_mul {x y : S} (hx : x ∈ Set.range R.embed) (hy : y ∈ Set.range R.embed) :
    R.coord (x * y) = R.coord x * R.coord y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [R.mul_embed, R.coord_embed, R.coord_embed, R.coord_embed]

/-- Inside the rectangular ideal one can insert a group-identity
element between two factors, even when their rows and columns differ. -/
theorem insert_neutral (i : I) (j : J) {x y : S}
    (hx : x ∈ Set.range R.embed) (hy : y ∈ Set.range R.embed) :
    (x * R.embed (i, 1, j)) * y = x * y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [R.mul_embed, R.mul_embed, R.mul_embed]
  simp

/-- The sandwich construction is multiplicative because inserting the
middle anchor inside the ideal is neutral. -/
noncomputable def extend (i : I) (j : J) : S →ₙ* H where
  toFun x := R.coord (R.embed (i, 1, j) * x * R.embed (i, 1, j))
  map_mul' x y := by
    let p := R.embed (i, 1, j)
    change R.coord (p * (x * y) * p) = R.coord (p * x * p) * R.coord (p * y * p)
    obtain ⟨a, ha⟩ := R.right_closed (i, 1, j) x
    obtain ⟨b, hb⟩ := R.right_closed (i, 1, j) y
    have hxp : p * x * p ∈ Set.range R.embed := by
      rw [← show R.embed a = p * x from ha]
      exact R.right_closed a p
    have hyp : p * y * p ∈ Set.range R.embed := by
      rw [← show R.embed b = p * y from hb]
      exact R.right_closed b p
    have hin := R.insert_neutral i j (R.right_closed (i, 1, j) x)
      (R.left_closed y (i, 1, j))
    have hpp : p * p = p := by
      dsimp only [p]
      rw [R.mul_embed]
      simp
    have hkeep (z : S) : p * (p * z) = p * z := by
      rw [← mul_assoc, hpp]
    have hins : (p * x * p) * (y * p) = (p * x) * (y * p) := hin
    have hxy : p * (x * y) * p = (p * x * p) * (p * y * p) := by
      simpa only [mul_assoc, hkeep] using hins.symm
    rw [hxy, R.coord_mul hxp hyp]

@[simp] theorem extend_embed (i : I) (j : J) (a : I × H × J) :
    R.extend i j (R.embed a) = a.2.1 := by
  change R.coord (R.embed (i, 1, j) * R.embed a * R.embed (i, 1, j)) = a.2.1
  rw [R.mul_embed, R.mul_embed, R.coord_embed]
  simp

/-- The extension is unique, hence independent of the anchor. -/
theorem existsUnique_extend (i : I) (j : J) :
    ∃! f : S →ₙ* H, ∀ a, f (R.embed a) = a.2.1 := by
  refine ⟨R.extend i j, R.extend_embed i j, ?_⟩
  intro f hf
  ext x
  let p := R.embed (i, 1, j)
  obtain ⟨a, ha⟩ := R.right_closed (i, 1, j) x
  obtain ⟨b, hb⟩ := R.right_closed a p
  have hs : R.embed b = p * x * p := by rw [hb, ha]
  change f x = R.coord (p * x * p)
  have hp : f p = 1 := hf (i, 1, j)
  calc
    f x = f (p * x * p) := by simp [map_mul, hp]
    _ = R.coord (p * x * p) := by rw [← hs, hf b, R.coord_embed]

end RectangularIdeal
end P11.FixedTyping
