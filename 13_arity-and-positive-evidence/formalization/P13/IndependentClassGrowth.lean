import P13.UniformReduction
import P13.OutsideBoundedShape
import P13.OneHoleGrowth
import P13.LowerExponentialDominates
import P13.TupleContext

/-! The distribution-class statistic of Theorem 2.4, with explicit
length and both observer values in the class. The accepted
languages range over all arities up to the specified bound. -/
namespace P13.Observation
open P11.FixedTyping Collect

variable {A S T : Type*} [Semigroup S] [Semigroup T]

def ClassEquiv (h : ℕ) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (x y : Word A) : Prop :=
  x.length=y.length ∧ extendTyping s x=extendTyping s y ∧ extendTyping t x=extendTyping t y ∧
    ∀ L, TupleContext.SubUpTo s L h → WordDist L x y

def outsideType (t : PosWord A →ₙ* T) (C : Tests T) : Set (Word A) :=
  (extendTyping t) ⁻¹' ((fun a : T => (a : WithOne T)) '' (safeIdeal C)ᶜ)

def restrictedClasses (h : ℕ) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (C : Tests T)
    (n : ℕ) : Set (Set (Word A)) :=
  (fun x => {y | ClassEquiv h s t y x}) '' ({w : Word A | w.length ≤ n}∩outsideType t C)

def PolynomialClasses (h : ℕ) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (C : Tests T) : Prop :=
  ∃ B d : ℕ, ∀ n, (restrictedClasses h s t C n).ncard  ≤  B*(n+1)^d

theorem ClassEquiv.refl (h : ℕ) (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (x : Word A) :
    ClassEquiv h s t x x := ⟨rfl,rfl,rfl,fun _ _ => WordDist.refl _⟩

theorem ClassEquiv.trans {h : ℕ} {s : PosWord A →ₙ* S} {t : PosWord A →ₙ* T} {x y z : Word A}
    (hx : ClassEquiv h s t x y) (hy : ClassEquiv h s t y z) : ClassEquiv h s t x z :=
  ⟨hx.1.trans hy.1,hx.2.1.trans hy.2.1,hx.2.2.1.trans hy.2.2.1,
    fun L hL => (hx.2.2.2 L hL).trans (hy.2.2.2 L hL)⟩

theorem ClassEquiv.symm {h : ℕ} {s : PosWord A →ₙ* S} {t : PosWord A →ₙ* T} {x y : Word A}
    (hx : ClassEquiv h s t x y) : ClassEquiv h s t y x :=
  ⟨hx.1.symm,hx.2.1.symm,hx.2.2.1.symm,fun L hL => (hx.2.2.2 L hL).symm⟩

theorem class_eq {h : ℕ} {s : PosWord A →ₙ* S} {t : PosWord A →ₙ* T} {x y : Word A}
    (he : ClassEquiv h s t x y) : {z | ClassEquiv h s t z x}={z | ClassEquiv h s t z y} :=
  Set.ext fun _ => ⟨fun hz => hz.trans he,fun hz => hz.trans he.symm⟩

theorem outsideType_pos {t : PosWord A →ₙ* T} {C : Tests T} {w : Word A}
    (hw : w∈outsideType t C) : w≠1 := by
  obtain ⟨x,_,he⟩ := hw
  intro h
  rw [h,map_one] at he
  exact WithOne.coe_ne_one he

theorem outsideType_iff {t : PosWord A →ₙ* T} {C : Tests T} (w : PosWord A) :
    w.val∈outsideType t C ↔ t w∉safeIdeal C := by
  change extendTyping t w.val∈(fun a : T => (a : WithOne T)) '' (safeIdeal C)ᶜ ↔ _
  rw [extendTyping_pos]
  constructor
  · rintro ⟨v,hv,he⟩
    exact (WithOne.coe_inj.mp he) ▸ hv
  · exact fun hw => ⟨_,hw,rfl⟩

theorem subUpTo_one_iff (s : PosWord A →ₙ* S) (L : Set (Word A)) :
    TupleContext.SubUpTo s L 1 ↔ SubOne L s := by
  constructor
  · exact fun h => (TupleContext.subAt_one_iff s L).mp (h 1 (by decide) le_rfl)
  · intro h d hd hu
    have he : d=1 := by omega
    subst d
    exact (TupleContext.subAt_one_iff s L).mpr h

theorem class_one_injective (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) :
    Function.Injective (fun x => {y | ClassEquiv 1 s t y x}) := by
  intro x y he
  have hx : x∈{z | ClassEquiv 1 s t z x} := ClassEquiv.refl _ _ _ _
  change {z | ClassEquiv 1 s t z x}={z | ClassEquiv 1 s t z y} at he
  rw [he] at hx
  exact one_hole_separates s (fun L hL => hx.2.2.2 L ((subUpTo_one_iff s L).mpr hL))

theorem restricted_classes_one_exp [Finite A] (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (C : Tests T) (hF : ¬RestrictedFibreCondition C t) :
    ∃ d>0, ∀ n>0, 2^n ≤ (restrictedClasses 1 s t C (d*n)).ncard := by
  classical
  obtain ⟨e,_,hSafe,d,hd,h⟩ := exponential_outside_safe t hF
  refine ⟨d,hd,?_⟩
  intro n hn
  obtain ⟨f,hf,hType⟩ := h n hn
  let code (a : Fin n→Bool) := (f a).val
  let cc (x : Word A) := {y | ClassEquiv 1 s t y x}
  let U : Set (Fin n→Bool) := Set.univ
  have hSub : (cc ∘ code) '' U ⊆ restrictedClasses 1 s t C (d*n) := by
    rintro _ ⟨x,_,rfl⟩
    refine ⟨code x,⟨(hType x).1.le,(outsideType_iff (f x)).mpr ?_⟩,rfl⟩
    rwa [(hType x).2]
  have hInj : Function.Injective (cc ∘ code) :=
    (class_one_injective s t).comp (Subtype.val_injective.comp hf)
  have hncard : ((cc ∘ code) '' U).ncard=2^n := by
    rw [Set.ncard_image_of_injective _ hInj]
    simp [U,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun]
  have hF : (restrictedClasses 1 s t C (d*n)).Finite :=
    ((Set.toFinite (Set.univ : Set (ShortWord A (d*n)))).image Subtype.val |>.subset
      (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)).image _
  rw [←hncard]
  exact Set.ncard_le_ncard hSub hF

theorem restricted_classes_one_poly_iff [Finite A] [Fintype T]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (C : Tests T)
    (onto : Function.Surjective t) :
    PolynomialClasses 1 s t C ↔ RestrictedFibreCondition C t := by
  constructor
  · intro hPoly
    by_contra hf
    obtain ⟨c,_,hE⟩ := restricted_classes_one_exp s t C hf
    obtain ⟨B,d,hP⟩ := hPoly
    obtain ⟨n,hn,hBig⟩ := P13.Lower.exists_exponential_beats_monomial (B*(c+1)^d) d
    have hSize : c*n+1 ≤ (c+1)*n := by rw [Nat.add_mul,Nat.one_mul]; omega
    have hu := (hE n hn).trans ((hP (c*n)).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hSize d)))
    rw [mul_pow,←Nat.mul_assoc] at hu
    exact (Nat.not_lt_of_ge hu) hBig
  · intro hf
    obtain ⟨c,hc⟩ := P13.OneHole.outside_bounded_shape t onto C hf
    obtain ⟨B,hB⟩ := bounded_shape_polynomial (A:=A) c 3
    refine ⟨B,3,?_⟩
    intro n
    let K := {w : Word A | w.length ≤ n ∧ BoundedShape c 3 w}
    let cc (x : Word A) := {y | ClassEquiv 1 s t y x}
    have hF : K.Finite := (Set.toFinite (Set.univ : Set (ShortWord A n)) |>.image Subtype.val).subset
      (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)
    have hs : restrictedClasses 1 s t C n ⊆ cc '' K := by
      rintro _ ⟨w,⟨hn,ht⟩,rfl⟩
      let w' : PosWord A := ⟨w,outsideType_pos ht⟩
      exact ⟨w,⟨hn,hc w' ((outsideType_iff w').mp ht)⟩,rfl⟩
    exact (Set.ncard_le_ncard hs (hF.image _)).trans ((Set.ncard_image_le hF).trans (hB n))

theorem normalize_joint_equiv [DecidableEq A] [DecidableEq S] [DecidableEq T] [Fintype A]
    [Fintype S] [Fintype T] (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) {h : ℕ}
    (hh : 2 ≤ h) (w : Word A) : ClassEquiv h s t w (normalize (joint s t) w) := by
  let v := normalize (joint s t) w
  have hs := normalize_sound (joint s t) w
  refine ⟨hs.length_eq,?_,?_,fun L hL =>
    hs.dist L (subTwo_joint t ((TupleContext.subAt_two_iff s L).mp (hL 2 (by decide) hh)))⟩
  all_goals
    by_cases hw : w=1
    · have hv : v=1 := FreeMonoid.length_eq_zero.mp (hs.length_eq ▸ (hw ▸ FreeMonoid.length_one))
      change _ = extendTyping _ v
      rw [hw,hv]
    · have hv : v≠1 := by
        intro h
        have hLen : w.length=v.length := hs.length_eq
        rw [h,FreeMonoid.length_one] at hLen
        exact hw (FreeMonoid.length_eq_zero.mp hLen)
      let p : PosWord A := ⟨w,hw⟩
      let q : PosWord A := ⟨v,hv⟩
      have he : joint s t p=joint s t q := WithOne.coe_inj.mp (by
        rw [←extendTyping_pos (joint s t) p,←extendTyping_pos (joint s t) q]
        exact hs.type_eq)
      change extendTyping _ p.val=extendTyping _ q.val
      rw [extendTyping_pos,extendTyping_pos]
      first
      | exact congrArg (fun b : S => (b : WithOne S)) (congrArg Prod.fst he)
      | exact congrArg (fun b : T => (b : WithOne T)) (congrArg Prod.snd he)

theorem restricted_classes_many_poly [DecidableEq A] [DecidableEq S] [DecidableEq T] [Fintype A]
    [Fintype S] [Fintype T] (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (C : Tests T)
    {h : ℕ} (hh : 2 ≤ h) :
    PolynomialClasses h s t C := by
  let j := joint s t
  let c := blockLength A (S×T)
  let d := Fintype.card A^c
  obtain ⟨R,hR,hRep⟩ := normalize_sharp_growth j
  refine ⟨Nat.card (Skeleton A c d),d,?_⟩
  intro n
  let K := {w : Word A | w.length ≤ n ∧ w.toList∈R.matches'}
  let cc (x : Word A) := {y | ClassEquiv h s t y x}
  have hFinite : K.Finite := (Set.toFinite (Set.univ : Set (ShortWord A n)) |>.image Subtype.val).subset
    (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)
  have hs : restrictedClasses h s t C n ⊆ cc '' K := by
    rintro _ ⟨w,⟨hn,ht⟩,rfl⟩
    have he := normalize_joint_equiv s t hh w
    exact ⟨normalize j w,⟨he.1 ▸ hn,(hRep w).1⟩,(class_eq he).symm⟩
  exact (Set.ncard_le_ncard hs (hFinite.image _)).trans ((Set.ncard_image_le hFinite).trans (hR n))

theorem restricted_classes_poly_iff [DecidableEq A] [DecidableEq S] [DecidableEq T] [Fintype A]
    [Fintype S] [Fintype T] (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (C : Tests T)
    (onto : Function.Surjective t) {h : ℕ} (hh : 0<h) :
    PolynomialClasses h s t C ↔ 2 ≤ h ∨ RestrictedFibreCondition C t := by
  by_cases h₂ : 2 ≤ h
  · exact ⟨fun _ => .inl h₂,fun _ => restricted_classes_many_poly s t C h₂⟩
  · have he : h=1 := by omega
    subst h
    simpa using restricted_classes_one_poly_iff s t C onto

/-- At one hole on the positive side the original outside-ideal
word is already its own representative, in a fixed regular cover. -/
theorem restricted_identity_representatives [Finite A] [Fintype T]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T) (C : Tests T)
    (onto : Function.Surjective t) (hF : RestrictedFibreCondition C t) :
    ∃ c : ℕ, ∃ R : RegularExpression A,
      (∀ w : Word A, w.toList∈R.matches' ↔ BoundedShape c 3 w) ∧
      ∀ w∈outsideType t C, w.toList∈R.matches' ∧ ClassEquiv 1 s t w w := by
  obtain ⟨c,R,hR,h⟩ := P13.OneHole.outside_bounded_regular t onto C hF
  refine ⟨c,R,hR,?_⟩
  intro w hw
  let v : PosWord A := ⟨w,outsideType_pos hw⟩
  exact ⟨h v ((outsideType_iff v).mp hw),ClassEquiv.refl _ _ _ _⟩

/-- At two or more holes the existing metered reduction runs on
the joint observer, retaining the original language promise. -/
theorem restricted_joint_representatives [DecidableEq A] [DecidableEq S] [DecidableEq T]
    [Fintype A] [Fintype S] [Fintype T] (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    {h : ℕ} (hh : 2 ≤ h) (cutAllowance : ℕ) :
    let c := blockLength A (S×T)
    let k := Fintype.card A^c
    ∃ (R : RegularExpression A) (bases : List (Word A)),
      (∀ w : Word A, w.toList∈R.matches' → Fits bases w) ∧
      (∀ n, ({w : Word A | w.length ≤ n ∧ w.toList∈R.matches'}).ncard ≤
        Nat.card (Skeleton A c k)*(n+1)^k) ∧
      ∀ w : Word A,
      let v := normalizeMetered (joint s t) cutAllowance w
      v.1.toList∈R.matches' ∧ ClassEquiv h s t w v.1 ∧
      v.2 ≤ w.length*(w.length+stepConstant c k cutAllowance)+7*w.length+12*k+2 := by
  obtain ⟨R,bs,hB,hCount,_,hNorm⟩ := uniform_reduction_metered (joint s t) cutAllowance
  refine ⟨R,bs,hB,hCount,fun w => ?_⟩
  obtain ⟨hIn,_,hCost⟩ := hNorm w
  exact ⟨hIn,by rw [normalizeMetered_fst]; exact normalize_joint_equiv s t hh w,hCost⟩

end P13.Observation
