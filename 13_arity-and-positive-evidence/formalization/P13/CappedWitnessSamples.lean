import P13.CappedWitnessDomains
import P13.CappedCompiledAdmitted
import P13.CappedSizeBound

/-! Polynomial-size characteristic samples for the actual capped learner,
with the original target rank cap. -/
namespace P13.MCFG.CappedWitnessDomains

open P11.FixedTyping P13.Lower P13.Completion P13.Collect P13.TupleContext
open P13.MCFG.TupleLearning.NativeLearner P13.NativeCappedOperator
open P13.MCFG.CappedPrivateLabels
variable {A S : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]
variable {f h : ℕ}
local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList = v.toList) FreeMonoid.toList.injective.eq_iff

theorem fixed_cap_samples_on_range (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hf : 0 < f) (hfh : f ≤ h) (hTwo : 2 ≤ h) (cap : ℕ) (hCap : 1 ≤ cap)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (Reg : RegularExpression A) (bases : List (Word A))
    (hReg : ∀ w : Word A, w.toList ∈ Reg.matches' → Fits bases w)
    (hMap : InNormalRange s {w : Word A | w.toList ∈ Reg.matches'}) :
    ∃ C D : ℕ,
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ) (e : Bool),
        Admitted s G τ f h → G.RuleRankLE cap →
        ∃ F : Finset (Word A),
          let g := (f+5)*G.g
          let n := 2*τ+max 1 cap*(C*(g+τ+1)^D)
          OperatorTexts.Characteristic (cappedCode bases Reg alphabet hf s cap) codeLanguage
            (withEmpty G.lang e) F ∧
          (∀ w ∈ F, w.toList ∈ Reg.matches' ∧ w.length ≤ n) ∧
          F.card ≤ ordinaryCountConstant S f cap*g+1 ∧
          (∑ w∈F, (w.length+1)) ≤ (ordinaryCountConstant S f cap*g+1)*(n+1) := by
  obtain ⟨C,D,hNames⟩ := targetNames_exists s hf hfh onto (.inl hTwo)
  refine ⟨C,D,?_⟩
  intro N _ G τ e ha hr
  letI := labelFintype G
  let GC := counted G
  have hA : Admitted s GC τ f h := compiled_admitted G s ha
  have hR : GC.RuleRankLE cap := by
    intro X p hp
    exact (compiled_rank G hr X p hp).trans (max_le hCap le_rfl)
  obtain ⟨P⟩ := hNames GC τ hA
  let P' := P.reduced hA.2.1 hfh hA.2.2.2.2.2 hTwo
  let F := normalizedEvidence P' e
  have hW (w : Word A) (hw : w ∈ evidenceWithEmpty P' e) :=
    witness_domain P hA hfh hTwo hCap hR (fun X q hq => compiled_singleton G X q hq) Reg hMap e w hw
  have hO := ordinary_characteristic P' hf hfh e hA hR
  have hValid := cappedCode_characteristic bases Reg alphabet all hf s cap hTwo hReg
    (withEmpty_promised s e hA.2.2.2.2.2) hW hO
  have hg : GC.g ≤ (f+5)*G.g := weighted_size G f ha.2.1
  let g := (f+5)*G.g
  let n := 2*τ+max 1 cap*(C*(g+τ+1)^D)
  have hMono : 2*τ+max 1 cap*(C*(GC.g+τ+1)^D) ≤ n := by
    have hBase : GC.g+τ+1 ≤ g+τ+1 := Nat.add_le_add_right (Nat.add_le_add_right hg _) _
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hBase _))) _
  have hLen (w : Word A) (hw : w ∈ F) := (normalizedEvidence_length P' hA.2.2.2.2.1 hR e hw).trans hMono
  have hCard : F.card ≤ ordinaryCountConstant S f cap*g+1 :=
    (normalizedEvidence_fixed_rank P' hA.2.1 hR e).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _)
  have hChar := hValid.1
  rw [show GC.lang = G.lang from compiled_language_eq G] at hChar
  refine ⟨F,hChar,?_,hCard,?_⟩
  · intro w hw
    refine ⟨?_,hLen w hw⟩
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    exact hMap v
  · calc
      _ ≤ ∑ _w∈F,(n+1) := Finset.sum_le_sum (fun w hw => Nat.add_le_add_right (hLen w hw) _)
      _ = F.card*(n+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hCard

theorem fixed_cap_samples (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hf : 0 < f) (hfh : f ≤ h) (hTwo : 2 ≤ h) (cap : ℕ) (hCap : 1 ≤ cap)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) :
    ∃ (Reg : RegularExpression A) (bases : List (Word A)) (C D : ℕ),
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ) (e : Bool),
        Admitted s G τ f h → G.RuleRankLE cap →
        ∃ F : Finset (Word A),
          let g := (f+5)*G.g
          let n := 2*τ+max 1 cap*(C*(g+τ+1)^D)
          OperatorTexts.Characteristic (cappedCode bases Reg alphabet hf s cap) codeLanguage
            (withEmpty G.lang e) F ∧
          (∀ w ∈ F, w.toList ∈ Reg.matches' ∧ w.length ≤ n) ∧
          F.card ≤ ordinaryCountConstant S f cap*g+1 ∧
          (∑ w∈F, (w.length+1)) ≤ (ordinaryCountConstant S f cap*g+1)*(n+1) := by
  obtain ⟨Reg,bases,hReg,_,_,hNorm⟩ := uniform_reduction_metered s 0
  exact ⟨Reg,bases,fixed_cap_samples_on_range s onto hf hfh hTwo cap hCap alphabet all Reg bases hReg
    (fun w => by simpa [normalizeMetered_fst] using (hNorm w).1)⟩

end P13.MCFG.CappedWitnessDomains
