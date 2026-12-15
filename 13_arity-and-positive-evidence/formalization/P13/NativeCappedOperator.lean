import P13.NativeCappedBasis
import P13.NativeEnlargedOperator
import P13.NativeOrdinaryCharacter
import P13.CollectScan

/-! Connect the revised fixed-cap domain enumeration to the ordinary
native learner through the exact enlarged-data interface. -/
namespace P13.NativeCappedOperator

open P11.FixedTyping P13.Collect P13.TupleContext
open P13.MCFG.TupleLearning.NativeLearner
open P13.CappedProductDomain (AtMost listAt)
open P13.NativeCappedBasis (fullFactor factors enumerate_fixed_cap)

variable {A S : Type} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S]
variable {f h : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def pool (bs : List (Word A)) (R : RegularExpression A) (alphabet : List A)
    (f cap : ℕ) (K : Finset (Word A)) : Finset (Word A) :=
  let l := K.sup FreeMonoid.length
  ((listAt (factors bs R alphabet l) (2*f*cap+2*f+1) l).map FreeMonoid.ofList).toFinset

omit [Fintype A] in
theorem pool_exact (bs : List (Word A)) (R : RegularExpression A)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (f cap : ℕ) (K : Finset (Word A))
    (hR : ∀ w : Word A, w.toList ∈ R.matches' → Fits bs w) (w : Word A) :
    w ∈ pool bs R alphabet f cap K ↔
      AtMost (fullFactor R) (2*f*cap+2*f+1) w.toList ∧ w.length ≤ K.sup FreeMonoid.length := by
  unfold pool
  rw [List.mem_toFinset,List.mem_map]
  have he := (enumerate_fixed_cap bs R alphabet all f cap (K.sup FreeMonoid.length) hR).1
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (he v).mp hv
  · intro hw
    exact ⟨w.toList,(he _).mpr hw,FreeMonoid.ofList_toList w⟩

def enlargedData (bs : List (Word A)) (R : RegularExpression A) (alphabet : List A)
    (s : PosWord A →ₙ* S) (f cap : ℕ) (K : Finset (Word A)) : Finset (Word A) :=
  NativeEnlargedOperator.extra (normalize s) (pool bs R alphabet f cap K) K

theorem enlargedData_exact (bs : List (Word A)) (R : RegularExpression A)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (s : PosWord A →ₙ* S)
    (f cap : ℕ) (K : Finset (Word A)) (hR : ∀ w : Word A, w.toList ∈ R.matches' → Fits bs w)
    (w : Word A) :
    w ∈ enlargedData bs R alphabet s f cap K ↔
      w ∈ K ∨ (AtMost (fullFactor R) (2*f*cap+2*f+1) w.toList ∧ normalize s w ∈ K) := by
  rw [enlargedData,NativeEnlargedOperator.exact_extra,pool_exact bs R alphabet all f cap K hR]
  constructor
  · rintro (hw | ⟨⟨hD,_⟩,hK⟩)
    · exact .inl hw
    · exact .inr ⟨hD,hK⟩
  · rintro (hw | ⟨hD,hK⟩)
    · exact .inl hw
    · refine .inr ⟨⟨hD,?_⟩,hK⟩
      rw [(normalize_sound s w).length_eq]
      exact Finset.le_sup (f:=FreeMonoid.length) hK

def cappedCode (bs : List (Word A)) (R : RegularExpression A) (alphabet : List A)
    (hf : 0<f) (s : PosWord A →ₙ* S) (cap : ℕ) (K : Finset (Word A)) : OrdinaryCode A f :=
  ordinaryCode hf s cap (enlargedData bs R alphabet s f cap K)

def cappedAccepts (bs : List (Word A)) (R : RegularExpression A) (alphabet : List A)
    (hf : 0<f) (s : PosWord A →ₙ* S) (cap : ℕ) (K : Finset (Word A)) (w : Word A) : Bool :=
  ordinaryAccepts hf s (enlargedData bs R alphabet s f cap K) cap w

theorem cappedAccepts_exact (bs : List (Word A)) (R : RegularExpression A)
    (alphabet : List A) (hf : 0<f) (s : PosWord A →ₙ* S) (cap : ℕ)
    (K : Finset (Word A)) (w : Word A) :
    cappedAccepts bs R alphabet hf s cap K w = true ↔
      w ∈ codeLanguage (cappedCode bs R alphabet hf s cap K) :=
  ordinaryCode_correct hf s cap (enlargedData bs R alphabet s f cap K) w

private theorem normalization_invariant (s : PosWord A →ₙ* S) {L : Set (Word A)}
    (hTwo : 2 ≤ h) (hL : SubUpTo s L h) (w : Word A) : w ∈ L ↔ normalize s w ∈ L := by
  have h2 : SubTwo L s := by
    intro _ _ _ _ hx hy hw
    exact (subAt_two_iff s L).mp (hL 2 (by decide) hTwo) hx hy hw
  simpa using ((normalize_sound s w).dist L h2) 1 1

theorem cappedCode_valid (bs : List (Word A)) (R : RegularExpression A) (alphabet : List A)
    (hf : 0<f) (s : PosWord A →ₙ* S) (cap : ℕ) (hfh : f ≤ h) (hTwo : 2 ≤ h) :
    OperatorTexts.Valid (cappedCode bs R alphabet hf s cap) codeLanguage {L | SubUpTo s L h} :=
  NativeEnlargedOperator.valid (normalize s) (pool bs R alphabet f cap)
    (ordinaryCode hf s cap) codeLanguage _ (fun _ hl => normalization_invariant s hTwo hl)
    (ordinaryCode_valid hf s cap hfh)

theorem cappedCode_characteristic (bs : List (Word A)) (R : RegularExpression A)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (hf : 0<f) (s : PosWord A →ₙ* S)
    (cap : ℕ) (hTwo : 2 ≤ h) (hR : ∀ w : Word A, w.toList ∈ R.matches' → Fits bs w)
    {L : Set (Word A)} (hL : SubUpTo s L h) {F : Finset (Word A)}
    (hD : ∀ w ∈ F, AtMost (fullFactor R) (2*f*cap+2*f+1) w.toList)
    (hF : OperatorTexts.Characteristic (ordinaryCode hf s cap) codeLanguage L F) :
    OperatorTexts.Characteristic (cappedCode bs R alphabet hf s cap) codeLanguage L
      (F.image (normalize s)) ∧
    (F.image (normalize s)).card ≤ F.card ∧
      (∑ w∈F.image (normalize s), (w.length+1)) ≤ ∑ w∈F, (w.length+1) := by
  refine ⟨NativeEnlargedOperator.characteristic (normalize s) (pool bs R alphabet f cap)
    (ordinaryCode hf s cap) codeLanguage (normalization_invariant s hTwo hL) ?_ hF,
    NativeEnlargedOperator.image_bounds (normalize s) F FreeMonoid.length
      (fun w => (normalize_sound s w).length_eq.symm)⟩
  intro K hK w hw
  refine (pool_exact bs R alphabet all f cap K hR w).2 ⟨hD w hw,?_⟩
  rw [(normalize_sound s w).length_eq]
  exact Finset.le_sup (f:=FreeMonoid.length) (hK (Finset.mem_image.mpr ⟨w,hw,rfl⟩))

end P13.NativeCappedOperator
