import P10.SemigroupPolynomial

namespace P10

structure MinimalTwoSidedIdeal {A : Type} [Mul A] (K : Set A) : Prop where
  ideal : TwoSidedIdeal K
  nonempty : K.Nonempty
  minimal : ∀ L : Set A, TwoSidedIdeal L → L.Nonempty → L ⊆ K → K ⊆ L

theorem exists_minimal_twoSidedIdeal {A : Type} [Mul A] [Fintype A] [Nonempty A] :
    ∃ K : Set A, MinimalTwoSidedIdeal K := by
  classical
  let P (n : Nat) := ∃ K : Set A, TwoSidedIdeal K ∧ K.Nonempty ∧ Nat.card K = n
  have hex : ∃ n, P n := ⟨_,Set.univ,⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩,
    ⟨Classical.choice inferInstance,trivial⟩,rfl⟩
  obtain ⟨K,hK,hKn,hKe⟩ := Nat.find_spec hex
  refine ⟨K,⟨hK,hKn,fun L hL hLn hsub => ?_⟩⟩
  have hmin : Nat.card K ≤ Nat.card L := hKe ▸ Nat.find_min' hex ⟨L,hL,hLn,rfl⟩
  letI := Fintype.ofFinite ↥K
  letI := Fintype.ofFinite ↥L
  let f (x : ↥L) : ↥K := ⟨x.val,hsub x.property⟩
  have hinj : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun z : ↥K => z.val) h)
  intro x hx
  by_contra hn
  have hmiss : (⟨x,hx⟩ : ↥K) ∉ Set.range f := by
    rintro ⟨y,hy⟩
    have hh : y.val = x := congrArg (fun z : ↥K => z.val) hy
    exact hn (hh ▸ y.property)
  have hlt := Fintype.card_lt_of_injective_of_not_mem f hinj hmiss
  simp only [Nat.card_eq_fintype_card] at hmin
  omega

theorem MinimalTwoSidedIdeal.sandwich_surj {A : Type} [Semigroup A] {K : Set A}
    (hK : MinimalTwoSidedIdeal K) (a b : A) (ha : a ∈ K) (hb : b ∈ K) :
    ∃ x ∈ K, ∃ y ∈ K, x*a*y=b := by
  let L := {z | ∃ x ∈ K, ∃ y ∈ K, x*a*y=z}
  have hi : TwoSidedIdeal L := by
    constructor
    · rintro t _ ⟨x,hx,y,hy,rfl⟩
      exact ⟨t*x,hK.ideal.1 _ _ hx,y,hy,by simp [mul_assoc]⟩
    · rintro _ t ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,hx,y*t,hK.ideal.2 _ _ hy,by simp [mul_assoc]⟩
  have hn : L.Nonempty := ⟨a*a*a,⟨a,ha,a,ha,rfl⟩⟩
  have hsub : L ⊆ K := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact hK.ideal.2 _ _ (hK.ideal.2 _ _ hx)
  exact hK.minimal L hi hn hsub hb

theorem MinimalTwoSidedIdeal.exists_idempotent {A : Type} [Semigroup A] [Fintype A]
    {K : Set A} (hK : MinimalTwoSidedIdeal K) : ∃ e ∈ K, e*e=e := by
  obtain ⟨x,hx⟩ := hK.nonempty
  obtain ⟨n,hn⟩ := exists_idempotent_positive_power x
  have hi (n) : positivePower x n ∈ K := by
    induction n with
    | zero => exact hx
    | succ n ih => exact hK.ideal.2 _ _ ih
  exact ⟨_,hi n,hn⟩

abbrev FixedCorner {A : Type} [Mul A] (e : A) := {x : A // e*x=x ∧ x*e=x}

instance fixedCornerMonoid {A : Type} [Semigroup A] (e : A) [Fact (e*e=e)] :
    Monoid (FixedCorner e) where
  one := ⟨e, Fact.out, Fact.out⟩
  mul x y := ⟨x.val*y.val, by rw [← mul_assoc,x.property.1],
    by rw [mul_assoc,y.property.2]⟩
  one_mul x := Subtype.ext x.property.1
  mul_one x := Subtype.ext x.property.2
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)

theorem finite_mul_eq_one_reverse {M : Type} [Monoid M] [Finite M] {a b : M}
    (h : a*b=1) : b*a=1 := by
  have hsur : Function.Surjective (fun x => a*x) := fun y => ⟨b*y,by
    dsimp only
    rw [← mul_assoc,h,one_mul]⟩
  exact Finite.injective_iff_surjective.mpr hsur (show a*(b*a)=a*1 by
    rw [← mul_assoc,h,one_mul,mul_one])

def cornerOf {A : Type} [Semigroup A] (e : A) [Fact (e*e=e)] (x : A) : FixedCorner e :=
  ⟨e*x*e, by rw [← mul_assoc,← mul_assoc,show e*e=e from Fact.out],
    by rw [mul_assoc,show e*e=e from Fact.out]⟩

theorem MinimalTwoSidedIdeal.corner_unit_surj {A : Type} [Semigroup A] [Finite A]
    {K : Set A} (hK : MinimalTwoSidedIdeal K) (e : A) [Fact (e*e=e)] (he : e ∈ K) :
    Function.Surjective (fun u : (FixedCorner e)ˣ => (u : FixedCorner e)) := by
  intro a
  have ha : a.val ∈ K :=
    a.property.1 ▸ hK.ideal.2 e a.val he
  obtain ⟨x,_,y,_,hxy⟩ := hK.sandwich_surj a.val e ha he
  let p := cornerOf e x
  let q := cornerOf e y
  have hp : p*a*q=1 := by
    apply Subtype.ext
    change (e*x*e*a.val)*(e*y*e)=e
    calc
      _ = e*x*(e*a.val*e)*y*e := by simp [mul_assoc]
      _ = e*(x*a.val*y)*e := by rw [a.property.1,a.property.2]; simp [mul_assoc]
      _ = e := by rw [hxy,show e*e=e from Fact.out,show e*e=e from Fact.out]
  have hqa : (q*p)*a=1 := by
    rw [mul_assoc]
    exact finite_mul_eq_one_reverse hp
  exact ⟨⟨a,q*p,finite_mul_eq_one_reverse hqa,hqa⟩,rfl⟩

end P10
