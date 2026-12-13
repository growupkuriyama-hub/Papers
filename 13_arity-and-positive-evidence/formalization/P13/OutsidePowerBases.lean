import P13.Observation
import P11.PositiveTyping
import Mathlib.Data.Finset.Image

/-! The fixed finite alphabet of bases in the outside-ideal
decomposition. Primitive roots need not be chosen canonically:
all positive prefixes of one name per exposed fibre suffice. -/
namespace P13.Observation
open P11.FixedTyping

variable {A T : Type*} [Semigroup T]

theorem extendTyping_surjective (t : PosWord A →ₙ* T) (onto : Function.Surjective t) :
    Function.Surjective (extendTyping t) := by
  intro x
  induction x using WithOne.recOneCoe with
  | one => exact ⟨1,map_one _⟩
  | coe e =>
    obtain ⟨w,hw⟩ := onto e
    exact ⟨w.val,(extendTyping_pos t w).trans (congrArg (fun z : T => (z : WithOne T)) hw)⟩

theorem exposed_word_extension (t : PosWord A →ₙ* T) (onto : Function.Surjective t)
    (C : Tests T) (w : PosWord A) (h : t w∉safeIdeal C) :
    ∃ e, Exposed C e ∧ ∃ l r : FreeMonoid A, extendTyping t (l*w.val*r)=(e : WithOne T) := by
  classical
  simp only [safeIdeal,Set.mem_setOf_eq,not_forall,not_imp_not,not_not] at h
  obtain ⟨e,he,l,r,hh⟩ := h
  obtain ⟨u,hu⟩ := extendTyping_surjective t onto l
  obtain ⟨v,hv⟩ := extendTyping_surjective t onto r
  refine ⟨e,he,u,v,?_⟩
  rwa [map_mul,map_mul,hu,hv,extendTyping_pos]

theorem finite_outside_bases [Fintype T] (t : PosWord A →ₙ* T) (onto : Function.Surjective t)
    (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ B : Finset (FreeMonoid A),
      ∀ w : PosWord A, t w∉safeIdeal C →
        ∃ a ∈ B, a≠1 ∧ ∃ n : ℕ, ∃ l r : FreeMonoid A, a^n=l*w.val*r := by
  classical
  choose name hn using onto
  let B (e : T) : Finset (FreeMonoid A) :=
    (Finset.range ((name e).val.length+1)).image
      (fun i => FreeMonoid.ofList ((name e).val.toList.take i))
  refine ⟨Finset.univ.biUnion B,?_⟩
  intro w hw
  obtain ⟨e,he,l,r,heq⟩ := exposed_word_extension t (fun z => ⟨name z,hn z⟩) C w hw
  have hne : l*w.val*r≠1 := by
    intro h
    have hh := congrArg FreeMonoid.length h
    simp only [FreeMonoid.length_mul,FreeMonoid.length_one] at hh
    exact w.property (FreeMonoid.length_eq_zero.mp (by omega))
  let v : PosWord A := ⟨l*w.val*r,hne⟩
  have hv : t v=e := WithOne.coe_inj.mp ((extendTyping_pos t v).symm.trans heq)
  obtain ⟨a,i,j,hi,hj⟩ := commute_common_power _ _ ((hFC e he) (name e) v (hn e) hv)
  have ha : a≠1 := by
    rintro rfl
    exact (name e).property (hi.trans (one_pow i))
  have hPos : i≠0 := by rintro rfl; exact (name e).property (hi.trans (pow_zero a))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  have hSplit : (name e).val.toList = a.toList++(a^k).toList := by
    rw [hi,pow_succ']; rfl
  have hTake : ((name e).val.toList.take a.length)=a.toList := by
    rw [hSplit]
    exact List.take_left
  have hiBound : a.length<(name e).val.length+1 := by
    have hLen := congrArg List.length hSplit
    simp only [List.length_append] at hLen
    change (name e).val.length=a.length+(a^k).length at hLen
    omega
  have hMem : a∈B e := Finset.mem_image.mpr
    ⟨a.length,Finset.mem_range.mpr hiBound,by rw [hTake,FreeMonoid.ofList_toList]⟩
  exact ⟨a,Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,hMem⟩,ha,j,l,r,hj.symm⟩

end P13.Observation
