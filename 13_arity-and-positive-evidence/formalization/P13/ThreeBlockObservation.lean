import P13.ThreeBlockSemigroup
import P11.PositiveTyping
import P13.Observation

namespace P13.ThreeBlockDFA
open P11.FixedTyping
open P13.Observation

variable {A S : Type} [Semigroup S]

noncomputable def wordValue (t : PosWord A →ₙ* S) (w : List A) : WithOne S :=
  extendTyping t (FreeMonoid.ofList w)

def positiveOfList (w : List A) (h : w ≠ []) : PosWord A :=
  ⟨FreeMonoid.ofList w, fun e => h (congrArg FreeMonoid.toList e)⟩

theorem wordValue_positive (t : PosWord A →ₙ* S) (w : List A) (h : w ≠ []) :
    wordValue t w = (t (positiveOfList w h) : WithOne S) :=
  extendTyping_pos t (positiveOfList w h)

theorem wordValue_surj {t : PosWord A →ₙ* S} (ht : Function.Surjective t) :
    Function.Surjective (wordValue t) := by
  intro s
  induction s using WithOne.recOneCoe with
  | one => exact ⟨[], map_one (extendTyping t)⟩
  | coe s =>
    obtain ⟨w, rfl⟩ := ht s
    exact ⟨w.val.toList, by simp [wordValue]⟩

noncomputable def acceptedType (C : Set S) (x : WithOne S) : Bool :=
  @decide (x ∈ (fun s : S => (s : WithOne S)) '' C) (Classical.propDecidable _)

omit [Semigroup S] in theorem acceptedType_eq_true {C : Set S} {x : WithOne S} :
    acceptedType C x = true ↔ x ∈ (fun s : S => (s : WithOne S)) '' C :=
  by simp [acceptedType]

omit [Semigroup S] in theorem acceptedType_eq_false {C : Set S} {x : WithOne S} :
    acceptedType C x = false ↔ x ∉ (fun s : S => (s : WithOne S)) '' C := by
  rw [← acceptedType_eq_true]
  cases acceptedType C x <;> simp

/-- Intrinsic condition for the positive word language of one test.
There is no mention of its recognizing semigroup on this side. -/
def BlockWitness (R : List A → Prop) : Prop :=
  ∃ pre post U V Z, 0 < U.length ∧ U.length = V.length ∧ U.length = Z.length ∧
    U ≠ V ∧ U ≠ Z ∧ V ≠ Z ∧
    ∀ w, product U V Z w → (R (pre ++ w ++ post) ↔ cleanProduct U V Z w)

def TestLanguage (t : PosWord A →ₙ* S) (C : Set S) (w : List A) : Prop :=
  wordValue t w ∈ (fun s : S => (s : WithOne S)) '' C

/-- Exact bridge to the existing exposed-idempotent and fibre predicates.
This tests one regular language, not all fibres of the recognizing morphism. -/
theorem test_fibre_failure_iff_blockWitness [Fintype S]
    (t : PosWord A →ₙ* S) (ht : Function.Surjective t) (C : Set S) :
    ¬ RestrictedFibreCondition {C} t ↔ BlockWitness (TestLanguage t C) := by
  classical
  letI : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))
  constructor
  · intro h
    unfold RestrictedFibreCondition CommFibre at h
    push_neg at h
    obtain ⟨e, ⟨hei, f, ⟨hfi, _, hef, hfe⟩, D, hD, p, q, ha, hr⟩, x, y, hx, hy, hxy⟩ := h
    have eqD : D = C := Set.mem_singleton_iff.mp hD
    subst D
    obtain ⟨pre, hp⟩ := wordValue_surj ht p
    obtain ⟨post, hq⟩ := wordValue_surj ht q
    obtain ⟨z, hz⟩ := ht f
    have zpos : 0 < z.val.toList.length := by
      apply List.length_pos_iff.mpr
      intro h
      apply z.property
      exact FreeMonoid.toList.injective h
    have hxy' : x.val.toList ++ y.val.toList ≠ y.val.toList ++ x.val.toList :=
      fun hh => hxy (FreeMonoid.toList.injective hh)
    obtain ⟨U,V,Z,upos,uvl,uzl,uv,uz,vz,spec⟩ :=
      exposed_to_three_blocks (by intro a b c; exact mul_assoc a b c) (wordValue t)
        (by intro a b; exact map_mul (extendTyping t) _ _)
        (by intro a; change a * extendTyping t 1 = a; rw [map_one, mul_one]) (acceptedType C) (e : WithOne S) (f : WithOne S)
        pre post x.val.toList y.val.toList z.val.toList
        (by simpa only [← WithOne.coe_mul] using congrArg (fun s : S => (s : WithOne S)) hei)
        (by simpa only [← WithOne.coe_mul] using congrArg (fun s : S => (s : WithOne S)) hef)
        (by simpa only [← WithOne.coe_mul] using congrArg (fun s : S => (s : WithOne S)) hfe)
        (by simpa only [← WithOne.coe_mul] using congrArg (fun s : S => (s : WithOne S)) hfi)
        (by simp [wordValue, hx]) (by simp [wordValue, hy]) (by simp [wordValue, hz])
        hxy' zpos (acceptedType_eq_true.mpr (by simpa only [hp, hq, passes] using ha))
        (acceptedType_eq_false.mpr (by simpa only [hp, hq, passes] using hr))
    exact ⟨pre,post,U,V,Z,upos,uvl,uzl,uv,uz,vz,
      fun w hw => acceptedType_eq_true.symm.trans (spec w hw)⟩
  · rintro ⟨pre,post,U,V,Z,hp,hv,hz,uv,uz,vz,spec⟩ h
    obtain ⟨x,y,z,hx,hy,hz',_,hxy,hty,hii,hjj,hij,hji,hdiff,ha,hr⟩ :=
      three_blocks_to_exposed (wordValue t) (map_one (extendTyping t))
        (fun a b => map_mul (extendTyping t) _ _) (acceptedType C) pre post U V Z
        hp hv hz uv uz vz (fun w hw => acceptedType_eq_true.trans (spec w hw))
    have expose : Exposed {C} (t (positiveOfList x hx)) := by
      rw [wordValue_positive t x hx] at hii hij hji hdiff ha
      simp only [wordValue_positive t z hz'] at hjj hij hji hdiff hr
      refine ⟨Option.some.inj hii, t (positiveOfList z hz'),
        ⟨Option.some.inj hjj, fun h => hdiff (congrArg _ h),
         Option.some.inj hij, Option.some.inj hji⟩,
        C, Set.mem_singleton _, wordValue t pre, wordValue t post,
        acceptedType_eq_true.mp ha, acceptedType_eq_false.mp hr⟩
    rw [wordValue_positive t y hy, wordValue_positive t x hx] at hty
    exact hxy (congrArg FreeMonoid.toList
      (h _ expose (positiveOfList x hx) (positiveOfList y hy) rfl (Option.some.inj hty)))

theorem restrictedFibreCondition_iff_each (t : PosWord A →ₙ* S) (Cs : Tests S) :
    RestrictedFibreCondition Cs t ↔ ∀ C ∈ Cs, RestrictedFibreCondition {C} t := by
  constructor
  · intro h C hC e
    rintro ⟨he,k,hk,D,hD,p,q,ha,hr⟩
    have de : D = C := Set.mem_singleton_iff.mp hD
    subst D
    exact h e ⟨he,k,hk,C,hC,p,q,ha,hr⟩
  · intro h e
    rintro ⟨he,k,hk,D,hD,p,q,ha,hr⟩
    exact h D hD e ⟨he,k,hk,D,Set.mem_singleton D,p,q,ha,hr⟩

theorem blockWitness_congr {R R' : List A → Prop} (h : ∀ w, R w ↔ R' w) :
    BlockWitness R ↔ BlockWitness R' := by
  constructor
  · rintro ⟨pre,post,U,V,Z,hp,hv,hz,uv,uz,vz,hs⟩
    exact ⟨pre,post,U,V,Z,hp,hv,hz,uv,uz,vz,
      fun w hw => (h _).symm.trans (hs w hw)⟩
  · rintro ⟨pre,post,U,V,Z,hp,hv,hz,uv,uz,vz,hs⟩
    exact ⟨pre,post,U,V,Z,hp,hv,hz,uv,uz,vz,
      fun w hw => (h _).trans (hs w hw)⟩

theorem test_fibre_independent_of_morphism {T : Type} [Semigroup T]
    [Fintype S] [Fintype T] (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (hs : Function.Surjective s) (ht : Function.Surjective t) (C : Set S) (D : Set T)
    (h : ∀ w, TestLanguage s C w ↔ TestLanguage t D w) :
    RestrictedFibreCondition {C} s ↔ RestrictedFibreCondition {D} t := by
  classical
  have eq := (test_fibre_failure_iff_blockWitness s hs C).trans
    ((blockWitness_congr h).trans (test_fibre_failure_iff_blockWitness t ht D).symm)
  simpa only [not_not] using not_congr eq


theorem family_failure_iff_some_blockWitness [Fintype S]
    (t : PosWord A →ₙ* S) (ht : Function.Surjective t) (Cs : Tests S) :
    ¬ RestrictedFibreCondition Cs t ↔ ∃ C ∈ Cs, BlockWitness (TestLanguage t C) := by
  classical
  rw [restrictedFibreCondition_iff_each]
  push_neg
  exact exists_congr fun C => and_congr_right fun _ => test_fibre_failure_iff_blockWitness t ht C

end P13.ThreeBlockDFA
