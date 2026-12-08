import P10.ReesTranslations

namespace P10

def sandwichCorner {A : Type} [Mul A] (e : A) : Set A :=
  Set.range (fun x => e*x*e)

theorem external_idempotent_corner_two {A : Type} [Semigroup A] [Fintype A]
    (K : Set A) (hK : TwoSidedIdeal K) (hKn : K.Nonempty)
    (e : A) (hei : e*e=e) (he : e ∉ K) :
    ∃ x y : A, x ∈ sandwichCorner e ∧ y ∈ sandwichCorner e ∧
      x*x=x ∧ y*y=y ∧ x≠y := by
  obtain ⟨b,_,hne,hbi,hel,her⟩ := two_idempotents_from_external K hK hKn e hei he
  refine ⟨e,b,⟨e,by dsimp only; rw [hei,hei]⟩,⟨b,by dsimp only; rw [hel,her]⟩,hei,hbi,Ne.symm hne⟩

def ReesIdealChart.idempotentAt {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (i : I) (l : J) : A :=
  C.element (i,(C.sandwich l i)⁻¹,l)

theorem ReesIdealChart.idempotent_coordinates {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (i : I) (g : G) (l : J)
    (he : C.element (i,g,l) * C.element (i,g,l) = C.element (i,g,l)) :
    C.element (i,g,l) = C.idempotentAt i l := by
  rw [C.product] at he
  have hg := congrArg (fun p : I × G × J => p.2.1) (C.injective he)
  change g*C.sandwich l i*g = g at hg
  have hh := congrArg (fun z => g⁻¹*z) hg
  have hh' : C.sandwich l i*g=1 := by simpa [← mul_assoc] using hh
  have hg' := congrArg (fun z => (C.sandwich l i)⁻¹*z) hh'
  have hg'' : g = (C.sandwich l i)⁻¹ := by simpa [← mul_assoc] using hg'
  simp [idempotentAt,hg'']

def ReesIdealChart.fiberMap {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (i : I) (l : J) (g : G) : A :=
  C.element (i,(C.sandwich l i)⁻¹*g,l)

theorem ReesIdealChart.fiberMap_product {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (i : I) (l : J) (g h : G) :
    C.fiberMap i l (g*h) = C.fiberMap i l g * C.fiberMap i l h := by
  rw [fiberMap,fiberMap,fiberMap,C.product]
  simp [mul_assoc]

theorem ReesIdealChart.corner_eq_fiber {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) (i : I) (l : J) :
    sandwichCorner (C.idempotentAt i l) = Set.range (C.fiberMap i l) := by
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨τ,ψ,h⟩ := C.right_translation hK i l s
    have he := h i (C.sandwich l i)⁻¹ l
    dsimp only [idempotentAt]
    rw [he,C.product]
    let g := (C.sandwich l i)⁻¹ * ψ l * C.sandwich (τ l) i * (C.sandwich l i)⁻¹
    exact ⟨C.sandwich l i * g,by simp [fiberMap,mul_assoc,g]⟩
  · rintro ⟨g,rfl⟩
    refine ⟨C.fiberMap i l g,?_⟩
    dsimp only [idempotentAt,fiberMap]
    rw [C.product,C.product]
    simp [mul_assoc]

theorem ReesIdealChart.group_corner {A G I J : Type} [Semigroup A] [Group G]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K)
    {e : A} (heK : e ∈ K) (hei : e*e=e) :
    ∃ f : G → A, Function.Injective f ∧
      Set.range f = sandwichCorner e ∧ f 1=e ∧
      (∀ g h, f (g*h)=f g*f h) := by
  obtain ⟨⟨i,g,l⟩,rfl⟩ := (C.coordinates _).mp heK
  have hs := C.idempotent_coordinates i g l hei
  rw [hs]
  refine ⟨C.fiberMap i l,?_,(C.corner_eq_fiber hK i l).symm,?_,C.fiberMap_product i l⟩
  · intro x y h
    have h' := congrArg (fun p : I × G × J => p.2.1) (C.injective h)
    exact mul_left_cancel h'
  · simp [fiberMap,idempotentAt]

def IsGroupCorner {A : Type} [Mul A] (e : A) : Prop :=
  ∃ (G : Type) (gG : Group G), letI := gG
    ∃ f : G → A, Function.Injective f ∧
      Set.range f = sandwichCorner e ∧ f 1=e ∧
      (∀ g h, f (g*h)=f g*f h)

theorem IsGroupCorner.idempotents_eq_identity {A : Type} [Mul A]
    {e : A} (h : IsGroupCorner e) {x : A} (hx : x ∈ sandwichCorner e) (hi : x*x=x) :
    x=e := by
  obtain ⟨G,gG,f,hf,hr,hone,hm⟩ := h
  letI := gG
  rw [← hr] at hx
  obtain ⟨g,rfl⟩ := hx
  have hg : g * g = g * 1 := hf (by rw [hm,hi,mul_one])
  rw [mul_left_cancel hg,hone]

theorem ReesIdealChart.local_groups_iff {A G I J : Type} [Semigroup A] [Group G] [Fintype A]
    {K : Set A} (C : ReesIdealChart A G I J K) (hK : TwoSidedIdeal K) (hKn : K.Nonempty) :
    (∀ e : A, e*e=e → e ∈ K) ↔ (∀ e : A, e*e=e → IsGroupCorner e) := by
  classical
  constructor
  · intro he e hei
    exact ⟨G,inferInstance,C.group_corner hK (he e hei) hei⟩
  · intro h e hei
    by_contra he
    obtain ⟨x,y,hx,hy,hxi,hyi,hne⟩ := external_idempotent_corner_two K hK hKn e hei he
    exact hne (((h e hei).idempotents_eq_identity hx hxi).trans
      ((h e hei).idempotents_eq_identity hy hyi).symm)

end P10
