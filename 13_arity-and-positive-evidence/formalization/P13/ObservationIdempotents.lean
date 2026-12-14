import P13.OutsideBoundedShape
import P13.OneHoleGrowth
import P13.CollectBoundedLanguage
import Mathlib.Algebra.Group.Commute.Units

/-! The exact grouped statements of Lemmas 3.2 and 3.3. A corner
group is expressed elementwise by invertibility in the corner. -/
namespace P13.Observation
open P11.FixedTyping

variable {A S : Type*} [Semigroup S]

theorem finite_monoid_group_iff {M : Type*} [Monoid M] [Finite M] :
    (∀ x : M, IsUnit x) ↔ (∀ x : M, x*x=x → x=1) := by
  constructor
  · intro h x hx
    obtain ⟨u,rfl⟩ := h x
    have he := congrArg (fun y : M => (↑u⁻¹ : M)*y) hx
    simpa only [←mul_assoc,Units.inv_mul,one_mul] using he
  · intro h x
    obtain ⟨n,hn,hE⟩ := exists_pos_idempotent_pow x
    exact (isUnit_pow_iff (a:=x) hn.ne').mp (by rw [h _ hE]; exact isUnit_one)

theorem idempotents_all [Finite S] (K : MinimalIdeal S) {e : S} (he : e*e=e) :
    (∃ k∈K.carrier,k*k=k ∧ e*k=k ∧ k*e=k) ∧
    (e∈K.carrier ↔ ¬ ∃ k, ProperBelow e k) ∧
    ((letI := Corner.monoid e he; ∀ x : Corner e, IsUnit x) ↔ ¬ ∃ k, ProperBelow e k) := by
  have hMin : e∈K.carrier ↔ ¬ ∃ k, ProperBelow e k := by
    have h := (K.transient_idempotent he).1.not
    classical
    simpa only [not_not] using h
  constructor
  · by_cases hE : e∈K.carrier
    · exact ⟨e,hE,he,he,he⟩
    · obtain ⟨k,hK,hh,_,hL,hR⟩ := K.exists_proper_idempotent he hE
      exact ⟨k,hK,hh,hL,hR⟩
  · exact ⟨hMin,(K.allUnits_corner_iff he).trans hMin⟩

theorem restricted_bounded_cover [Finite A] [Fintype S]
    (t : PosWord A →ₙ* S) (onto : Function.Surjective t)
    (C : Tests S) (h : RestrictedFibreCondition C t) :
    ∃ (Reg : RegularExpression A) (basis : List (Word A)),
      (∀ w : Word A, w.toList∈Reg.matches' → Collect.Fits basis w) ∧
      ∀ w : PosWord A, t w∉safeIdeal C → w.val.toList∈Reg.matches' := by
  obtain ⟨c,Reg,hReg,hR⟩ := OneHole.outside_bounded_regular t onto C h
  obtain ⟨basis,hBasis⟩ := Collect.all_bounded_shape_fit (A:=A) c 3
  exact ⟨Reg,basis,fun w hw => hBasis w ((hReg w).mp hw),hR⟩


end P13.Observation
