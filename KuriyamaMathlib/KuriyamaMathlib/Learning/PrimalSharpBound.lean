import KuriyamaMathlib.Learning.PrimalConvergence

/-! Sharper data bound from the audited ordered-tuple budget.
Do not change the manuscript's existing theorem: this is a separate
strengthening under the very same relational learner hypotheses. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1

theorem primal_candidate_stage_sharp_bound {M : Type*}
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
    3*2^n-n-5 ≤ (sampleSize Di+r)*(sampleSize Di)^(2*k+1) := by
  let R := PrimalStageRules Dt J (deletedLanguage n) r k obs e mul
  let I := primalStageInitial Dt (deletedLanguage n) k obs
  let d := sampleSize Di
  have hd : 1 ≤ d := by omega
  have hs : SoundPrefixedPoint R I
      (fun A => typedClosure (grammarLanguage R I) (↑(primalKernel A)) obs (primalType A)) := by
    rw [show grammarLanguage R I=deletedLanguage n from hL]
    exact hSPP
  have hK : ∀ A : PrimalNT Dt obs k, primalKernel A ⊆ allSampleFactors Di :=
    fun A => A.property.1.trans (sampleFactors_monotone hsub)
  have hN := small_kernel_labels_card (allSampleFactors Di) primalKernel k hK
    (fun A => A.property.2.1) (fun A => A.property.2.2.1)
    (primalKernel_injective Dt obs k)
  have hE := allSampleFactors_card Di hD
  have hcardN : Fintype.card (PrimalNT Dt obs k) ≤ d^(2*k) := by
    rw [pow_mul]
    exact hN.trans (Nat.pow_le_pow_left hE k)
  have hρ : ∀ A rhs, R A rhs → rhs.length ≤ d+r := by
    intro A rhs hr
    exact (primalStage_rhs_length Dt J _ r k obs e mul A rhs hr).trans
      (Nat.add_le_add_right (sampleSize_mono hsub) r)
  have hb := deleted_typed_kernel_lower_bound R I (fun A => ↑(primalKernel A))
    obs primalType (primalStage_typed Dt J _ r k obs e mul hnil happend)
    (fun A => A.property.2.2.2) n hn hL hs (d+r) d hρ
    (fun A w hw => allSampleFactor_length Di w (hK A hw))
  rw [max_eq_left hd] at hb
  calc
    3*2^n-n-5 ≤ (d+r)*Fintype.card (PrimalNT Dt obs k)*d := hb
    _ ≤ (d+r)*d^(2*k)*d :=
      Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ hcardN)
    _ = (d+r)*d^(2*k+1) := by rw [pow_succ]; ring

open Letter

theorem primal_convergence_sharp_bound {M : Type*}
    (D : Nat → Finset (Word Letter)) (n r k i : Nat)
    (hn : 2 ≤ n) (hk : 1 ≤ k)
    (obs : Word Letter → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage n)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w ∈ deletedLanguage n, ∃ t ≥ i+1, w ∈ D t)
    (hs : PrimalStabilizes D (deletedLanguage n) r k obs e mul i) :
    3*2^n-n-5 ≤ (sampleSize (D i)+r)*(sampleSize (D i))^(2*k+1) := by
  let L := deletedLanguage n
  let B := primalReset D L r k obs e mul i
  let J := ContextsOf (↑(D i) : Set (Word Letter))
  let R := PrimalStageRules B J L r k obs e mul
  let I := primalStageInitial B L k obs
  obtain ⟨hL,_,hSPP⟩ := primal_run_sound D L r k i hk obs e mul
    hnil happend hD hm hcover hs
  change grammarLanguage R I=L at hL
  have hb : B ⊆ D i := primalReset_subsample D L r k obs e mul hm i
  have hu : unaryWord n ∈ L := by
    apply (deleted_iff_marked (unaryWord_mem n)).mpr
    cases n with
    | zero => omega
    | succ n => simp [unaryWord_succ]
  have hw : unaryWord n ∈ grammarLanguage R I := by rw [hL]; exact hu
  have ha : unaryOpen ∈ unaryWord n := (deleted_iff_marked hu.1).mp hu
  obtain ⟨A,rhs,hr,_⟩ := generated_terminal_seen R I unaryOpen (unaryWord n) hw ha
  obtain ⟨parts,last,_,_,v,hv,_⟩ := hr.1.2
  have hvD := hb hv
  have hvne : v ≠ [] := by
    intro he
    exact deletedLanguage_no_epsilon n (he ▸ hD i hvD)
  have hlen : 0 < v.length := by
    cases v with
    | nil => exact False.elim (hvne rfl)
    | cons a v => simp
  have hsize := sample_word_charge (D i) v hvD
  exact primal_candidate_stage_sharp_bound B (D i) J obs e mul hnil happend
    n r k hn (by omega) hb hL hSPP


end KuriyamaMathlib.BracketedDoubling
