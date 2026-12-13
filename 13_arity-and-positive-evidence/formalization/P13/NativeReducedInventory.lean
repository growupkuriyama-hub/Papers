import P13.NativeLearnerValid
import P13.UniformReduction
import P13.BoundedWordEnumeration

/-! A fixed bounded expression supplies the executable inventory for
the uncapped reduced operator. A regular-language check retains the
sharp normalization codomain rather than its larger product cover. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Collect

variable {A S : Type*} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S]
variable {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def maximumLength (K : Finset (Word A)) : ℕ := K.sup FreeMonoid.length

omit [DecidableEq A] [Fintype A] in
theorem maximumLength_spec {K : Finset (Word A)} {w : Word A} (hw : w∈K) :
    w.length≤maximumLength K := Finset.le_sup (f:=FreeMonoid.length) hw

def inventory (bs : List (Word A)) (R : RegularExpression A) (l : ℕ) : Finset (Word A) :=
  BoundedWordEnumeration.words bs l (fun w => R.rmatch w.toList)

omit [Fintype A] in
theorem inventory_exact (bs : List (Word A)) (R : RegularExpression A) (l : ℕ)
    (hR : ∀ w : Word A, w.toList∈R.matches' → Fits bs w) (w : Word A) :
    w∈inventory bs R l ↔ w.length≤l ∧ w.toList∈R.matches' := by
  rw [inventory,BoundedWordEnumeration.words_exact]
  constructor
  · rintro ⟨_,hL,hM⟩
    exact ⟨hL,(RegularExpression.rmatch_iff_matches' _ _).mp hM⟩
  · rintro ⟨hL,hM⟩
    exact ⟨hR w hM,hL,(RegularExpression.rmatch_iff_matches' _ _).mpr hM⟩

def uncappedReducedAccepts (bs : List (Word A)) (R : RegularExpression A) (hf : 0<f)
    (s : PosWord A →ₙ* S) (K : Finset (Word A)) (w : Word A) : Bool :=
  let l := maximumLength K
  reducedAccepts (inventory bs R l) hf s K l w

theorem uncapped_reduced_covers (bs : List (Word A)) (R : RegularExpression A) (hf : 0<f)
    (s : PosWord A →ₙ* S) (K : Finset (Word A)) {w : Word A} (hw : w∈K) :
    uncappedReducedAccepts bs R hf s K w=true :=
  reduced_covers _ hf s K _ hw

theorem uncapped_reduced_sound (bs : List (Word A)) (R : RegularExpression A) (hf : 0<f)
    (s : PosWord A →ₙ* S) (K : Finset (Word A)) {L : Set (Word A)} {h : ℕ} (hAr : f≤h)
    (hTwo : 2≤h) (hL : TupleContext.SubUpTo s L h) (hK : (K : Set (Word A))⊆L)
    {w : Word A} (hw : uncappedReducedAccepts bs R hf s K w=true) :
    w∈L := reduced_comparison_sound _ hf s K _ hL hAr hTwo hK hw

end P13.MCFG.TupleLearning.NativeLearner
