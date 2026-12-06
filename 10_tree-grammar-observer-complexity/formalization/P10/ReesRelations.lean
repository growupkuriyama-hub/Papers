import P10.ReesCorners

namespace P10

def semigroupObserverCongruence {A : Type} [Semigroup A] (E : Setoid A)
    (hl : ∀ s x y, E.r x y → E.r (s*x) (s*y))
    (hr : ∀ s x y, E.r x y → E.r (x*s) (y*s)) :
    ObserverCongruence (semigroupObserver : Algebra (semigroupSignature A) A) where
  eqv := E
  compatible := by
    intro f v w h
    cases f with
    | some p => exact E.refl p
    | none =>
      change E.r (v (0 : Fin 2)*v (1 : Fin 2)) (w (0 : Fin 2)*w (1 : Fin 2))
      exact E.trans (hr (v 1) (v 0) (w 0) (h 0)) (hl (w 0) (v 1) (w 1) (h 1))

def TwoSidedIdeal.reesCongruence {A : Type} [Semigroup A] {K : Set A}
    (hK : TwoSidedIdeal K) :
    ObserverCongruence (semigroupObserver : Algebra (semigroupSignature A) A) :=
  semigroupObserverCongruence
    ⟨fun x y => x=y ∨ x ∈ K ∧ y ∈ K, by
      constructor
      · exact fun _ => Or.inl rfl
      · intro x y h
        rcases h with rfl | ⟨hx,hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy,hx⟩
      · intro x y z h h'
        rcases h with rfl | ⟨hx,hy⟩
        · exact h'
        rcases h' with rfl | ⟨_,hz⟩
        · exact Or.inr ⟨hx,hy⟩
        · exact Or.inr ⟨hx,hz⟩⟩
    (fun s x y h => by
      rcases h with rfl | ⟨hx,hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hK.1 s x hx,hK.1 s y hy⟩)
    (fun s x y h => by
      rcases h with rfl | ⟨hx,hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hK.2 x s hx,hK.2 y s hy⟩)

def ReesIdealChart.outerRelation {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (x y : A) : Prop :=
  x=y ∨ ∃ i l g h, C.element (i,g,l)=x ∧ C.element (i,h,l)=y

def ReesIdealChart.outerSetoid {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) : Setoid A where
  r := C.outerRelation
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · intro x y h
      rcases h with rfl | ⟨i,l,g,h,hx,hy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,l,h,g,hy,hx⟩
    · intro x y z h h'
      rcases h with rfl | ⟨i,l,g,h,hx,hy⟩
      · exact h'
      rcases h' with rfl | ⟨i',l',g',h',hy',hz⟩
      · exact Or.inr ⟨i,l,g,h,hx,hy⟩
      have hc := C.injective (hy.trans hy'.symm)
      have hi : i=i' := congrArg Prod.fst hc
      have hl : l=l' := congrArg (fun t : I × G × J => t.2.2) hc
      subst i'
      subst l'
      exact Or.inr ⟨i,l,g,h',hx,hz⟩

def ReesIdealChart.outerCongruence {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) :
    ObserverCongruence (semigroupObserver : Algebra (semigroupSignature A) A) :=
  semigroupObserverCongruence C.outerSetoid
    (fun s x y h => by
      rcases h with rfl | ⟨i,l,g,h,rfl,rfl⟩
      · exact Or.inl rfl
      · obtain ⟨σ,φ,he⟩ := C.left_translation hK i l s
        exact Or.inr ⟨σ i,l,φ i*g,φ i*h,(he i g l).symm,(he i h l).symm⟩)
    (fun s x y h => by
      rcases h with rfl | ⟨i,l,g,h,rfl,rfl⟩
      · exact Or.inl rfl
      · obtain ⟨τ,ψ,he⟩ := C.right_translation hK i l s
        exact Or.inr ⟨i,τ l,g*ψ l,h*ψ l,(he i g l).symm,(he i h l).symm⟩)

theorem ReesIdealChart.outer_le_ideal {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) :
    ∀ x y, (C.outerCongruence hK).eqv.r x y → (hK.reesCongruence).eqv.r x y := by
  intro x y h
  rcases h with rfl | ⟨i,l,g,h,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨(C.coordinates _).mpr ⟨_,rfl⟩,(C.coordinates _).mpr ⟨_,rfl⟩⟩

end P10
