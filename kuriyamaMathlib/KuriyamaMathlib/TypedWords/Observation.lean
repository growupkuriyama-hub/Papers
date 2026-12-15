import KuriyamaMathlib.Foundation.TransientFibreCondition

/-! Independent observation in Paper 13, Section 2. The substitution
morphism is intentionally absent from these definitions. -/
namespace KuriyamaMathlib.TypedWords.Observation

open KuriyamaMathlib.Foundation.FixedTyping

variable {S A : Type*} [Semigroup S]

abbrev Tests (S : Type*) := Set (Set S)

/-- A test is applied to a positive value with arbitrary (possibly
empty) left and right surroundings. Only the surroundings use WithOne. -/
def passes (C : Set S) (p q : WithOne S) (x : S) : Prop :=
  p * (x : WithOne S) * q ∈ (fun z : S => (z : WithOne S)) '' C

@[simp] theorem passes_empty {C : Set S} {x : S} : passes C 1 1 x ↔ x ∈ C := by
  constructor
  · intro h
    obtain ⟨y,hy,hxy⟩ := (show (x : WithOne S) ∈
      (fun z : S => (z : WithOne S)) '' C from by simpa only [passes,one_mul,mul_one] using h)
    exact (Option.some.inj hxy) ▸ hy
  · intro h
    simpa only [passes,one_mul,mul_one] using
      (Set.mem_image_of_mem (fun z : S => (z : WithOne S)) h)

def Exposed (C : Tests S) (e : S) : Prop :=
  e * e = e ∧ ∃ k, ProperBelow e k ∧ ∃ P ∈ C, ∃ p q, passes P p q e ∧ ¬passes P p q k

def safeIdeal (C : Tests S) : Set S :=
  {x | ∀ e, Exposed C e → ∀ p q : WithOne S, p * (x : WithOne S) * q ≠ (e : WithOne S)}

theorem safe_left {C : Tests S} {a x : S} (hx : x ∈ safeIdeal C) :
    a*x ∈ safeIdeal C := by
  intro e he p q h
  exact hx e he (p * (a : WithOne S)) q (by simpa only [WithOne.coe_mul,mul_assoc] using h)

theorem safe_right {C : Tests S} {a x : S} (hx : x ∈ safeIdeal C) :
    x*a ∈ safeIdeal C := by
  intro e he p q h
  exact hx e he p ((a : WithOne S) * q) (by simpa only [WithOne.coe_mul,mul_assoc] using h)

theorem not_exposed_of_safe {C : Tests S} {e : S} (he : e ∈ safeIdeal C) : ¬Exposed C e :=
  fun hx => he e hx 1 1 (by simp)

private theorem close_left (I : Set S) (hl : ∀ a x : S, x ∈ I → a*x ∈ I)
    (p : WithOne S) (x : S) (hx : x ∈ I) :
    ∃ z ∈ I, p * (x : WithOne S) = (z : WithOne S) := by
  induction p using WithOne.recOneCoe with
  | one => exact ⟨x,hx,by simp⟩
  | coe a => exact ⟨a*x,hl a x hx,(WithOne.coe_mul a x).symm⟩

private theorem close_right (I : Set S) (hr : ∀ a x : S, x ∈ I → x*a ∈ I)
    (p : WithOne S) (x : S) (hx : x ∈ I) :
    ∃ z ∈ I, (x : WithOne S) * p = (z : WithOne S) := by
  induction p using WithOne.recOneCoe with
  | one => exact ⟨x,hx,by simp⟩
  | coe a => exact ⟨x*a,hr a x hx,(WithOne.coe_mul x a).symm⟩

/-- The greatest two-sided ideal avoiding the exposed idempotents. -/
theorem safe_maximal {C : Tests S} (I : Set S)
    (hl : ∀ a x : S, x ∈ I → a*x ∈ I) (hr : ∀ a x : S, x ∈ I → x*a ∈ I)
    (havoid : ∀ e ∈ I, ¬Exposed C e) :
    I ⊆ safeIdeal C := by
  intro x hx e he p q hpq
  obtain ⟨y,hy,hy'⟩ := close_left I hl p x hx
  obtain ⟨z,hz,hz'⟩ := close_right I hr q y hy
  rw [hy',hz'] at hpq
  exact havoid e (Option.some.inj hpq ▸ hz) he

theorem exposed_implies_transient [Finite S] (K : MinimalIdeal S)
    {C : Tests S} {e : S} (he : Exposed C e) : e ∉ K.carrier := by
  obtain ⟨hid,k,hk,_⟩ := he
  exact ((K.transient_idempotent hid).1).mpr ⟨k,hk⟩

theorem minimal_subset_safe [Finite S] (K : MinimalIdeal S) (C : Tests S) :
    K.carrier ⊆ safeIdeal C :=
  safe_maximal K.carrier (fun _ _ => K.mul_mem_left) (fun _ _ => K.mul_mem_right)
    (fun _ he hx => exposed_implies_transient K hx he)

theorem exposed_all_iff [Finite S] (K : MinimalIdeal S) (e : S) :
    Exposed (Set.univ : Tests S) e ↔ e*e=e ∧ e ∉ K.carrier := by
  constructor
  · intro h
    exact ⟨h.1,exposed_implies_transient K h⟩
  · rintro ⟨hid,ht⟩
    obtain ⟨k,_,hk⟩ := K.exists_proper_idempotent hid ht
    exact ⟨hid,k,hk,{e},Set.mem_univ _,1,1,passes_empty.mpr (Set.mem_singleton _),
      fun h => hk.2.1 (Set.mem_singleton_iff.mp (passes_empty.mp h))⟩

def RestrictedFibreCondition (C : Tests S) (t : PosWord A →ₙ* S) : Prop :=
  ∀ e, Exposed C e → CommFibre t e

/-- Reuses the Paper 11 characterization of transient idempotents,
not just the spelling of its hypothesis. -/
theorem all_tests_iff_paper11 [Finite S] (K : MinimalIdeal S) (t : PosWord A →ₙ* S) :
    RestrictedFibreCondition Set.univ t ↔ FibreCondition K t := by
  constructor
  · intro h e he ht
    exact h e ((exposed_all_iff K e).mpr ⟨he,ht⟩)
  · intro h e he
    exact h e he.1 (exposed_implies_transient K he)

theorem smaller_family {C D : Tests S} (h : C ⊆ D) {t : PosWord A →ₙ* S}
    (hD : RestrictedFibreCondition D t) : RestrictedFibreCondition C t := by
  rintro e ⟨he,k,hk,P,hP,p,q,hyes,hno⟩
  exact hD e ⟨he,k,hk,P,h hP,p,q,hyes,hno⟩

end KuriyamaMathlib.TypedWords.Observation
