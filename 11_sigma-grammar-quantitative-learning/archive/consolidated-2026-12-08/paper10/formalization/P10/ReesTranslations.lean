import P10.SemigroupObstruction

namespace P10

-- Rees coordinates supplied as a hypothesis; constructing them for the
-- minimal ideal of an arbitrary finite semigroup is a separate theorem.
structure ReesIdealChart (A G I J : Type) [Semigroup A] [Group G]
    (K : Set A) where
  element : I × G × J → A
  injective : Function.Injective element
  coordinates : ∀ x, x ∈ K ↔ ∃ p, element p = x
  sandwich : J → I → G
  product : ∀ i g l j h m,
    element (i,g,l) * element (j,h,m) = element (i,g * sandwich l j * h,m)

theorem ReesIdealChart.left_translation {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K)
    (j : I) (l₀ : J) (s : A) :
    ∃ (σ : I → I) (φ : I → G), ∀ i g l,
      s * C.element (i,g,l) = C.element (σ i,φ i * g,l) := by
  classical
  have hc (i : I) : ∃ q, C.element q = s * C.element (i,(C.sandwich l₀ j)⁻¹,l₀) :=
    (C.coordinates _).mp (hK.1 _ _ ((C.coordinates _).mpr ⟨_,rfl⟩))
  choose q hq using hc
  refine ⟨fun i => (q i).1,fun i => (q i).2.1 * C.sandwich (q i).2.2 j,?_⟩
  intro i g l
  have he : C.element (i,(C.sandwich l₀ j)⁻¹,l₀) * C.element (j,g,l) =
      C.element (i,g,l) := by rw [C.product]; simp
  calc
    _ = (s * C.element (i,(C.sandwich l₀ j)⁻¹,l₀)) * C.element (j,g,l) := by
      rw [mul_assoc,he]
    _ = _ := by
      rw [← hq i]
      dsimp only
      obtain ⟨i',g',l'⟩ := q i
      exact C.product i' g' l' j g l

theorem ReesIdealChart.right_translation {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K)
    (j : I) (l₀ : J) (s : A) :
    ∃ (τ : J → J) (ψ : J → G), ∀ i g l,
      C.element (i,g,l) * s = C.element (i,g * ψ l,τ l) := by
  classical
  have hc (l : J) : ∃ q, C.element q = C.element (j,(C.sandwich l₀ j)⁻¹,l) * s :=
    (C.coordinates _).mp (hK.2 _ _ ((C.coordinates _).mpr ⟨_,rfl⟩))
  choose q hq using hc
  refine ⟨fun l => (q l).2.2,fun l => C.sandwich l₀ (q l).1 * (q l).2.1,?_⟩
  intro i g l
  have he : C.element (i,g,l₀) * C.element (j,(C.sandwich l₀ j)⁻¹,l) =
      C.element (i,g,l) := by rw [C.product]; simp [mul_assoc]
  calc
    _ = C.element (i,g,l₀) * (C.element (j,(C.sandwich l₀ j)⁻¹,l) * s) := by
      rw [← mul_assoc,he]
    _ = _ := by
      rw [← hq l]
      dsimp only
      obtain ⟨j',g',l'⟩ := q l
      rw [C.product,mul_assoc]

end P10
