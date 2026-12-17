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

namespace P11.FixedTyping.Smoke

/-- A genuinely nonrectangular Rees matrix over the two-element group:
the normalization matrix is 1 everywhere except at (1,1). -/
private structure NonrectCell where
  row : Bool
  coord : Bool
  col : Bool
  deriving DecidableEq

private instance : Semigroup NonrectCell where
  mul x y := ⟨x.row, (x.coord ^^ (x.col && y.row)) ^^ y.coord, y.col⟩
  mul_assoc x y z := by
    change NonrectCell.mk _ ((((x.coord ^^ (x.col && y.row)) ^^ y.coord) ^^
      (y.col && z.row)) ^^ z.coord) _ =
      NonrectCell.mk _ ((x.coord ^^ (x.col && y.row)) ^^
        ((y.coord ^^ (y.col && z.row)) ^^ z.coord)) _
    simp only [Bool.xor_assoc]
    rfl

private def anchor : NonrectCell := ⟨true,true,true⟩
private def gap : NonrectCell := ⟨false,false,false⟩

example : anchor * anchor = anchor := rfl
example : anchoredProduct anchor [1] = (anchor : WithOne NonrectCell) := rfl
example : anchoredProduct anchor [↑gap] ≠ (anchor : WithOne NonrectCell) := by
  intro h
  have hh : some (NonrectCell.mk true false true) = some (NonrectCell.mk true true true) := h
  have hb := congrArg NonrectCell.coord (Option.some.inj hh)
  cases hb
example : anchoredProduct anchor [↑gap, ↑gap] = (anchor : WithOne NonrectCell) := rfl

end P11.FixedTyping.Smoke

namespace P11.FixedTyping.Smoke

private def a : FreeMonoid Unit := FreeMonoid.of ()
private def evenLen : Set (FreeMonoid Unit) := {w | w.length % 2 = 0}

private theorem parity_subst : WordSubst evenLen (1 : FreeMonoid Unit →* FreeMonoid Unit) := by
  rintro x y _ ⟨l,r,hx,hy⟩ p q
  change (l*x*r).length % 2 = 0 at hx
  change (l*y*r).length % 2 = 0 at hy
  change (p*x*q).length % 2 = 0 ↔ (p*y*q).length % 2 = 0
  simp only [FreeMonoid.length_mul] at *
  omega

/-- Both shifts are tested in the same ambient context. -/
example : IsPeriod evenLen a (a^2) 2 := by
  have hh := accepted_iff_period (a := a) (z := a^2) parity_subst (by simp)
    (l := 1) (r := 1) 0 2 (by change 2 % 2 = 0; decide)
  exact hh.mp (by change 4 % 2 = 0; decide)

example : ¬ IsPeriod evenLen a (a^2) 1 := by
  have hh := accepted_iff_period (a := a) (z := a^2) parity_subst (by simp)
    (l := 1) (r := 1) 0 1 (by change 2 % 2 = 0; decide)
  intro h
  have hw := hh.mpr h
  change 3 % 2 = 0 at hw
  omega

end P11.FixedTyping.Smoke
