import P10.MinimalIdeal

namespace P10

abbrev ReesLeft {A : Type} [Mul A] (e : A) := {l : A // e*l=e ∧ l*e=l}
abbrev ReesRight {A : Type} [Mul A] (e : A) := {r : A // e*r=r ∧ r*e=e}

section
variable {A : Type} [Semigroup A] (e : A) [Fact (e*e=e)]

abbrev cornerVal (g : (FixedCorner e)ˣ) : A := ((g : FixedCorner e) : A)

@[simp] theorem cornerVal_one : cornerVal e (1 : (FixedCorner e)ˣ) = e := rfl
theorem cornerVal_mul (g h : (FixedCorner e)ˣ) :
    cornerVal e (g*h) = cornerVal e g * cornerVal e h := rfl
theorem cornerVal_left (g : (FixedCorner e)ˣ) : e * cornerVal e g = cornerVal e g :=
  ((g : FixedCorner e).property).1
theorem cornerVal_right (g : (FixedCorner e)ˣ) : cornerVal e g * e = cornerVal e g :=
  ((g : FixedCorner e).property).2
theorem cornerVal_injective : Function.Injective (cornerVal e) :=
  fun _ _ h => Units.ext (Subtype.ext h)

def representElem (p : ReesLeft e × (FixedCorner e)ˣ × ReesRight e) : A :=
  p.1.val * cornerVal e p.2.1 * p.2.2.val

theorem representElem_mul_e (l : ReesLeft e) (g : (FixedCorner e)ˣ) (r : ReesRight e) :
    representElem e (l,g,r) * e = l.val * cornerVal e g := by
  change (l.val*cornerVal e g*r.val)*e = _
  rw [mul_assoc (l.val*cornerVal e g),r.property.2, mul_assoc,cornerVal_right]

theorem e_mul_representElem (l : ReesLeft e) (g : (FixedCorner e)ˣ) (r : ReesRight e) :
    e * representElem e (l,g,r) = cornerVal e g * r.val := by
  change e*(l.val*cornerVal e g*r.val) = _
  rw [← mul_assoc,← mul_assoc,l.property.1,cornerVal_left]

theorem representElem_injective : Function.Injective (representElem e) := by
  rintro ⟨l,g,r⟩ ⟨l',g',r'⟩ h
  have hg : g=g' := by
    apply cornerVal_injective e
    have hh := congrArg (fun x => e*(x*e)) h
    dsimp only at hh
    rwa [representElem_mul_e,representElem_mul_e,← mul_assoc,← mul_assoc,
      l.property.1,l'.property.1,cornerVal_left,cornerVal_left] at hh
  subst g'
  have hl : l=l' := by
    apply Subtype.ext
    have hh := congrArg (fun x => (x*e)*cornerVal e g⁻¹) h
    dsimp only at hh
    rwa [representElem_mul_e,representElem_mul_e,mul_assoc,mul_assoc,← cornerVal_mul,
      mul_inv_cancel,cornerVal_one,l.property.2,l'.property.2] at hh
  have hr : r=r' := by
    apply Subtype.ext
    have hh := congrArg (fun x => cornerVal e g⁻¹*(e*x)) h
    dsimp only at hh
    rwa [e_mul_representElem,e_mul_representElem,← mul_assoc,← mul_assoc,← cornerVal_mul,
      inv_mul_cancel,cornerVal_one,r.property.1,r'.property.1] at hh
  subst l'
  subst r'
  rfl

variable [Finite A] {K : Set A} (hK : MinimalTwoSidedIdeal K) (he : e ∈ K)

noncomputable def liftCorner (x : FixedCorner e) : (FixedCorner e)ˣ :=
  (hK.corner_unit_surj e he x).choose

@[simp] theorem liftCorner_val (x : FixedCorner e) :
    cornerVal e (liftCorner e hK he x) = x.val :=
  congrArg Subtype.val (hK.corner_unit_surj e he x).choose_spec

include hK he in
theorem representElem_surj {x : A} (hx : x ∈ K) :
    ∃ p, representElem e p=x := by
  obtain ⟨p,_,q,_,hpq⟩ := hK.sandwich_surj e x he hx
  let u := p*e
  let v := e*q
  have hu : u*e=u := by rw [show u = p*e from rfl,mul_assoc,show e*e=e from Fact.out]
  have hv : e*v=v := by rw [show v = e*q from rfl,← mul_assoc,show e*e=e from Fact.out]
  have huv : u*v=x := by
    change (p*e)*(e*q)=x
    rw [← mul_assoc,mul_assoc p e e,show e*e=e from Fact.out,hpq]
  let g := liftCorner e hK he (cornerOf e u)
  let h := liftCorner e hK he (cornerOf e v)
  have hg : cornerVal e g=e*u := by simp [g,cornerOf,mul_assoc,hu]
  have hh : cornerVal e h=v*e := by simp [h,cornerOf,← mul_assoc,hv]
  have hg₁ : cornerVal e g * cornerVal e g⁻¹ = e := by
    rw [← cornerVal_mul,mul_inv_cancel,cornerVal_one]
  have hg₂ : cornerVal e g⁻¹ * cornerVal e g = e := by
    rw [← cornerVal_mul,inv_mul_cancel,cornerVal_one]
  have hh₁ : cornerVal e h * cornerVal e h⁻¹ = e := by
    rw [← cornerVal_mul,mul_inv_cancel,cornerVal_one]
  have hh₂ : cornerVal e h⁻¹ * cornerVal e h = e := by
    rw [← cornerVal_mul,inv_mul_cancel,cornerVal_one]
  let l : ReesLeft e := ⟨u*cornerVal e g⁻¹,⟨by rw [← mul_assoc,← hg,hg₁],
    by rw [mul_assoc,cornerVal_right]⟩⟩
  let r : ReesRight e := ⟨cornerVal e h⁻¹*v,⟨by rw [← mul_assoc,cornerVal_left],
    by rw [mul_assoc,← hh,hh₂]⟩⟩
  refine ⟨(l,g*h,r),?_⟩
  change (u*cornerVal e g⁻¹) * cornerVal e (g*h) * (cornerVal e h⁻¹*v) = x
  rw [cornerVal_mul]
  calc
    _ = (u*(cornerVal e g⁻¹*cornerVal e g)) * ((cornerVal e h*cornerVal e h⁻¹)*v) := by
      simp [mul_assoc]
    _ = _ := by rw [hg₂,hh₁,hu,hv,huv]

include hK he in
noncomputable def MinimalTwoSidedIdeal.reesChartAt :
    ReesIdealChart A (FixedCorner e)ˣ (ReesLeft e) (ReesRight e) K where
  element := representElem e
  injective := representElem_injective e
  coordinates x := ⟨representElem_surj e hK he, by
    rintro ⟨⟨l,g,r⟩,rfl⟩
    have hl : l.val ∈ K := l.property.2 ▸ hK.ideal.1 l.val e he
    exact hK.ideal.2 _ _ (hK.ideal.2 _ _ hl)⟩
  sandwich r l := liftCorner e hK he ⟨r.val*l.val, by
    rw [← mul_assoc,r.property.1], by rw [mul_assoc,l.property.2]⟩
  product := by
    intro l g r l' g' r'
    have h : cornerVal e (liftCorner e hK he (⟨r.val*l'.val,
        by rw [← mul_assoc,r.property.1],by rw [mul_assoc,l'.property.2]⟩ : FixedCorner e))
        = r.val*l'.val := liftCorner_val _ _ _ _
    change (l.val*cornerVal e g*r.val)*(l'.val*cornerVal e g'*r'.val) =
      l.val*cornerVal e (g*_*g')*r'.val
    rw [cornerVal_mul,cornerVal_mul,h]
    simp [mul_assoc]

end

theorem MinimalTwoSidedIdeal.rees_representation {A : Type} [Semigroup A] [Fintype A]
    {K : Set A} (hK : MinimalTwoSidedIdeal K) :
    ∃ (G I J : Type) (gG : Group G), Nonempty I ∧ Nonempty J ∧
      @Nonempty (@ReesIdealChart A G I J inferInstance gG K) := by
  obtain ⟨e,he,hee⟩ := hK.exists_idempotent
  letI : Fact (e*e=e) := ⟨hee⟩
  exact ⟨(FixedCorner e)ˣ,ReesLeft e,ReesRight e,inferInstance,
    ⟨⟨e,hee,hee⟩⟩,⟨⟨e,hee,hee⟩⟩,⟨MinimalTwoSidedIdeal.reesChartAt e hK he⟩⟩

end P10
