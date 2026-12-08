import P11

open FreeMonoid P11.FixedTyping

namespace P11.FixedTyping.Smoke

private def ab : FreeMonoid Bool := ofList [true, false]
private def ba : FreeMonoid Bool := ofList [false, true]

example : ab * ba ≠ ba * ab := by
  intro h
  have he := congrArg FreeMonoid.toList h
  change [true, false, false, true] = [false, true, true, false] at he
  cases he

example : ∃ r : FreeMonoid Bool, ∃ m n : ℕ, ab ^ 2 = r ^ m ∧ ab ^ 3 = r ^ n := by
  apply commute_common_power
  rfl

/-- A concrete two-row/two-column rectangular ideal with group H; the
underlying group is left arbitrary, in particular it may be nonabelian. -/
private structure Cell (H : Type*) where
  row : Bool
  coord : H
  col : Bool

private instance {H} [Group H] : Semigroup (Cell H) where
  mul a b := ⟨a.row, a.coord * b.coord, b.col⟩
  mul_assoc a b c := by
    change Cell.mk _ ((a.coord * b.coord) * c.coord) _ =
      Cell.mk _ (a.coord * (b.coord * c.coord)) _
    rw [mul_assoc]
    rfl

private def exampleIdeal {H} [Group H] : RectangularIdeal (Cell H) Bool H Bool where
  embed := fun (i, g, j) => ⟨i, g, j⟩
  injective := by
    rintro ⟨i, g, j⟩ ⟨i', g', j'⟩ h
    change Cell.mk i g j = Cell.mk i' g' j' at h
    cases h
    rfl
  mul_embed := by rintro ⟨i, g, j⟩ ⟨i', g', j'⟩; rfl
  left_closed := by rintro ⟨i, g, j⟩ ⟨i', g', j'⟩; exact ⟨(i, g*g', j'), rfl⟩
  right_closed := by rintro ⟨i, g, j⟩ ⟨i', g', j'⟩; exact ⟨(i, g*g', j'), rfl⟩

example {H} [Group H] (h : H) :
    (exampleIdeal (H := H)).extend true true ⟨false, h, false⟩ = h :=
  (exampleIdeal (H := H)).extend_embed true true (false, h, false)

end P11.FixedTyping.Smoke
