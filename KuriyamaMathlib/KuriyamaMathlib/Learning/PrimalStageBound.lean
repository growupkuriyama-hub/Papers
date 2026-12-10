import KuriyamaMathlib.Learning.PrimalCandidates

/-! Connect the actual finite candidate stage to the audited primal
data bound. Reset data are a subsample of the current positive data.
The SPP and target equality are discharged by stable-stage soundness
once reset coverage for the full run is supplied. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u
variable {α : Type u} [DecidableEq α]

theorem sampleSize_mono {D E : Finset (Word α)} (h : D ⊆ E) :
    sampleSize D ≤ sampleSize E := by
  classical
  unfold sampleSize
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

namespace BracketedDoubling

theorem primal_candidate_stage_bound {M : Type*}
    (Dt Di : Finset (Word Letter)) (J : Set (Context Letter))
    (obs : Word Letter → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (n r k : Nat) (hn : 2 ≤ n) (hD : 2 ≤ sampleSize Di) (hsub : Dt ⊆ Di)
    (hL : grammarLanguage (PrimalStageRules Dt J (deletedLanguage n) r k obs e mul)
      (primalStageInitial Dt (deletedLanguage n) k obs)=deletedLanguage n)
    (hSPP : SoundPrefixedPoint
      (PrimalStageRules Dt J (deletedLanguage n) r k obs e mul)
      (primalStageInitial Dt (deletedLanguage n) k obs)
      (fun A => typedClosure (deletedLanguage n) (↑(primalKernel A)) obs (primalType A))) :
    3*2^n-n-5 ≤ (2*r+1)*(sampleSize Di)^(2*k+2) := by
  let R := PrimalStageRules Dt J (deletedLanguage n) r k obs e mul
  let I := primalStageInitial Dt (deletedLanguage n) k obs
  have hs : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (↑(primalKernel A)) obs (primalType A)) := by
    rw [show grammarLanguage R I=deletedLanguage n from hL]
    exact hSPP
  apply primal_data_lower_bound Di R I primalKernel obs primalType n r k hn hD hL
    (primalStage_typed Dt J _ r k obs e mul hnil happend)
    (fun A => A.property.2.2.2) hs
    (fun A => A.property.1.trans (sampleFactors_monotone hsub))
    (fun A => A.property.2.1) (fun A => A.property.2.2.1)
  · intro A B he
    apply primalKernel_injective Dt obs k
    exact congrArg Prod.fst he
  · intro A rhs hr
    have h := primalStage_rhs_length Dt J (deletedLanguage n) r k obs e mul A rhs hr
    have hb := sampleSize_mono hsub
    have hc : sampleSize Di ≤ (r+1)*sampleSize Di := by
      simpa using Nat.mul_le_mul_right (sampleSize Di) (show 1 ≤ r+1 by omega)
    omega

end BracketedDoubling
end KuriyamaMathlib
