import P10.AbsorbingLayer

namespace P10

theorem semigroupReesAdjacent {A : Type} [Semigroup A] {I J : Set A}
    (hJ : TwoSidedIdeal J) (hJI : J ⊆ I) (hJn : J.Nonempty)
    (hL : ∀ x y, x ∈ I → x*y ∈ J) (hR : ∀ x y, y ∈ I → x*y ∈ J) :
    let e := hJ.reesCongruence
    ∃ C : ObserverCongruence e.quotAlg,
      C.LinearAbelian ∧ ∀ x y : A,
        C.eqv.r (e.toQuot x) (e.toQuot y) ↔ x=y ∨ x ∈ I ∧ y ∈ I := by
  classical
  intro e
  obtain ⟨b,hb⟩ := hJn
  let z := e.toQuot b
  let D : Set (Quotient e.eqv) := e.toQuot '' I
  have hp (x y : A) :
      e.quotAlg.op none ![e.toQuot x,e.toQuot y] = e.toQuot (x*y) := by
    have he : ![e.toQuot x,e.toQuot y] = fun i => e.toQuot (![x,y] i) := by
      funext i
      have hi : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
      rcases hi i with rfl | rfl <;> rfl
    rw [he,e.op_toQuot]
    rfl
  have hzero (x : A) (hx : x ∈ J) : e.toQuot x = z :=
    e.toQuot_eq.mpr (Or.inr ⟨hx,hb⟩)
  have hl (x y : Quotient e.eqv) (hx : x ∈ D) : e.quotAlg.op none ![x,y] = z := by
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := e.toQuot_surjective y
    exact (hp x y).trans (hzero _ (hL _ _ hx))
  have hr (x y : Quotient e.eqv) (hy : y ∈ D) : e.quotAlg.op none ![x,y] = z := by
    obtain ⟨y,hy,rfl⟩ := hy
    obtain ⟨x,rfl⟩ := e.toQuot_surjective x
    exact (hp x y).trans (hzero _ (hR _ _ hy))
  have hD (x : A) : e.toQuot x ∈ D ↔ x ∈ I := by
    constructor
    · rintro ⟨u,hu,he⟩
      rcases e.toQuot_eq.mp he with rfl | ⟨_,hx⟩
      · exact hu
      · exact hJI hx
    · exact fun hx => ⟨x,hx,rfl⟩
  refine ⟨absorbingCollapse e.quotAlg D z hl hr,
    absorbingCollapse_linearAbelian e.quotAlg D z hl hr,?_⟩
  intro x y
  change (e.toQuot x = e.toQuot y ∨ e.toQuot x ∈ D ∧ e.toQuot y ∈ D) ↔ _
  rw [hD,hD,e.toQuot_eq]
  change ((x=y ∨ x ∈ J ∧ y ∈ J) ∨ x ∈ I ∧ y ∈ I) ↔ _
  constructor
  · rintro ((h | ⟨hx,hy⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨hJI hx,hJI hy⟩
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

end P10
