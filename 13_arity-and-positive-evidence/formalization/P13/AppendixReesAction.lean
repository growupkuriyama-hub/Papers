import P11.MinimalCorner
import Mathlib.Algebra.Group.Basic

/-! Ambient multiplication in Rees coordinates. The row is fixed by
right multiplication, the column by left multiplication, and each
right step changes the group coordinate by a factor depending only
on the former column and the element applied. -/
namespace P13.AppendixRees

open P11.FixedTyping

variable {S I H J : Type*} [Semigroup S] [Group H]

structure Coordinates (K : MinimalIdeal S) (I H J : Type*) [Group H] where
  P : J → I → H
  pack : I × H × J ≃ {x : S // x ∈ K.carrier}
  multiplication : ∀ (i : I) (g : H) (j : J) (i' : I) (g' : H) (j' : J),
    (pack (i,g,j)).val * (pack (i',g',j')).val = (pack (i,g*P j i'*g',j')).val

namespace Coordinates
variable {K : MinimalIdeal S} (R : Coordinates K I H J)

abbrev val (p : I × H × J) : S := (R.pack p).val

@[simp] theorem val_coord (x : S) (hx : x ∈ K.carrier) :
    R.val (R.pack.symm ⟨x,hx⟩) = x := by simp [val]

def rightAnchor (i₀ : I) (j : J) : I × H × J := (i₀,(R.P j i₀)⁻¹,j)

def leftAnchor (j₀ : J) (i : I) : I × H × J := (i,(R.P j₀ i)⁻¹,j₀)

theorem right_anchor_identity (i₀ i : I) (g : H) (j : J) :
    R.val (i,g,j) * R.val (R.rightAnchor i₀ j) = R.val (i,g,j) := by
  simp [rightAnchor,R.multiplication,mul_assoc]

theorem left_anchor_identity (j₀ j : J) (i : I) (g : H) :
    R.val (R.leftAnchor j₀ i) * R.val (i,g,j) = R.val (i,g,j) := by
  simp [leftAnchor,R.multiplication]

def rightAction (i₀ : I) (j : J) (y : S) : H × J :=
  let p := R.pack.symm ⟨R.val (R.rightAnchor i₀ j)*y,
    K.mul_mem_right (R.pack (R.rightAnchor i₀ j)).property⟩
  (R.P j p.1*p.2.1,p.2.2)

def leftAction (j₀ : J) (i : I) (y : S) : I × H :=
  let p := R.pack.symm ⟨y*R.val (R.leftAnchor j₀ i),
    K.mul_mem_left (R.pack (R.leftAnchor j₀ i)).property⟩
  (p.1,p.2.1*R.P p.2.2 i)

theorem right_multiply (i₀ i : I) (g : H) (j : J) (y : S) :
    R.val (i,g,j)*y = R.val (i,g*(R.rightAction i₀ j y).1,(R.rightAction i₀ j y).2) := by
  let p := R.pack.symm ⟨R.val (R.rightAnchor i₀ j)*y,
    K.mul_mem_right (R.pack (R.rightAnchor i₀ j)).property⟩
  have hp : R.val p = R.val (R.rightAnchor i₀ j)*y := R.val_coord ..
  change _ = R.val (i,g*(R.P j p.1*p.2.1),p.2.2)
  rw [←R.right_anchor_identity i₀ i g j,mul_assoc,←hp]
  rcases p with ⟨i',g',j'⟩
  rw [R.multiplication,mul_assoc]

theorem left_multiply (j₀ j : J) (i : I) (g : H) (y : S) :
    y*R.val (i,g,j) = R.val ((R.leftAction j₀ i y).1,(R.leftAction j₀ i y).2*g,j) := by
  let p := R.pack.symm ⟨y*R.val (R.leftAnchor j₀ i),
    K.mul_mem_left (R.pack (R.leftAnchor j₀ i)).property⟩
  have hp : R.val p = y*R.val (R.leftAnchor j₀ i) := R.val_coord ..
  change _ = R.val (p.1,(p.2.1*R.P p.2.2 i)*g,j)
  rw [←R.left_anchor_identity j₀ j i g,←mul_assoc,←hp]
  rcases p with ⟨i',g',j'⟩
  exact R.multiplication i' g' j' i g j

theorem left_column (j₀ : J) {x : S} (hx : x ∈ K.carrier) (y : S) :
    (R.pack.symm ⟨y*x,K.mul_mem_left hx⟩).2.2 = (R.pack.symm ⟨x,hx⟩).2.2 := by
  let p := R.pack.symm ⟨x,hx⟩
  have hp : R.val p = x := R.val_coord x hx
  change (R.pack.symm ⟨y*x,K.mul_mem_left hx⟩).2.2=p.2.2
  have hV := R.left_multiply j₀ p.2.2 p.1 p.2.1 y
  simp only [Prod.mk.eta] at hV
  rw [hp] at hV
  let p' := ((R.leftAction j₀ p.1 y).1,(R.leftAction j₀ p.1 y).2*p.2.1,p.2.2)
  have hsub : ⟨y*x,K.mul_mem_left hx⟩ = R.pack p' := Subtype.ext hV
  rw [hsub,R.pack.symm_apply_apply]

end Coordinates

end P13.AppendixRees
