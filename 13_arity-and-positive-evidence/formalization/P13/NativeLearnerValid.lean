import P13.NativeLearnerSound

/-! Complete data-coverage and comparison-language soundness for
the executable hypothesis factories. Characteristic sample replay
requires a separate bridge from the annotated target presentation. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.TupleContext P13.MCFG.TupleLearning.Candidates
open P13.Collect

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f h : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

theorem ordinary_covers (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : ℕ)
    {w : Word A} (hw : w∈K) : ordinaryAccepts hf s K R w=true := by
  apply (ordinaryAccepts_correct hf s K R w).mpr
  by_cases hEmpty : w=1
  · exact .inr ⟨hEmpty,hEmpty ▸ hw⟩
  · exact .inl (positive_data_covered (pool K) s id K hf (ordinarySource K) R hw hEmpty)

theorem ordinary_comparison_sound (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A))
    (R : ℕ) {L : Set (Word A)} (hL : SubUpTo s L h) (hAr : f≤h) (hK : (K : Set (Word A))⊆L)
    {w : Word A} (hw : ordinaryAccepts hf s K R w=true) : w∈L := by
  rcases (ordinaryAccepts_correct hf s K R w).mp hw with hW|⟨rfl,hW⟩
  · exact native_sound (pool K) s id K hf (ordinarySource K) R hL hAr hK (fun _ => Iff.rfl) hW
  · exact hK hW

variable [Fintype A] [Fintype S]

theorem reduced_covers (B : Finset (Word A)) (hf : 0<f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : ℕ) {w : Word A} (hw : w∈K) :
    reducedAccepts B hf s K R w=true := by
  apply (reducedAccepts_correct B hf s K R w).mpr
  by_cases hEmpty : w=1
  · exact .inr ⟨hEmpty,hEmpty ▸ hw⟩
  · exact .inl (positive_data_covered B s (normalize s) K hf reducedSource R hw hEmpty)

theorem reduced_comparison_sound (B : Finset (Word A)) (hf : 0<f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : ℕ) {L : Set (Word A)} (hL : SubUpTo s L h)
    (hAr : f≤h) (hTwo : 2≤h) (hK : (K : Set (Word A))⊆L)
    {w : Word A} (hw : reducedAccepts B hf s K R w=true) : w∈L := by
  rcases (reducedAccepts_correct B hf s K R w).mp hw with hW|⟨rfl,hW⟩
  · have hS : SubTwo L s := (subAt_two_iff s L).mp (hL 2 (by decide) hTwo)
    have hC (u : Word A) : normalize s u∈L ↔ u∈L := by
      have h' := ((normalize_sound s u).dist L hS) 1 1
      simpa only [one_mul,mul_one] using h'.symm
    exact native_sound B s (normalize s) K hf reducedSource R hL hAr hK hC hW
  · exact hK hW

end P13.MCFG.TupleLearning.NativeLearner
