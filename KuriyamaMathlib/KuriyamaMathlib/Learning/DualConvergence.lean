import KuriyamaMathlib.Learning.DualStableStage
import KuriyamaMathlib.Learning.DualStageBound

/-! The actual reset recurrence, with the first sample as the initial
reset. Only the reset sample is retained; the test factors are rebuilt
at every stage. Convergence here means stabilization of the rule and
initial predicates, not just equality of their generated languages.
No theorem asserting eventual convergence is needed or claimed. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u z
variable {α : Type u} {M : Type z} [DecidableEq α]

noncomputable def dualReset
    (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) :
    Nat → Finset (Word α)
  | 0 => D 0
  | t+1 => by
    classical
    let old := dualReset D L r k obs e mul t
    let E : Set (Word α) := ↑(allSampleFactors (D t))
    exact if (↑(D (t+1)) : Set (Word α)) ⊆ grammarLanguage
        (DualStageRules (↑old) E L r k obs e mul)
        (dualStageInitial (↑old) E L k obs)
      then old else D (t+1)

noncomputable def dualRunRules (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) (t : Nat) :
    MixedRules (DualLabel α M) α :=
  DualStageRules (↑(dualReset D L r k obs e mul t)) (↑(allSampleFactors (D t)))
    L r k obs e mul

noncomputable def dualRunInitial (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) (t : Nat) :
    Set (DualLabel α M) :=
  dualStageInitial (↑(dualReset D L r k obs e mul t)) (↑(allSampleFactors (D t))) L k obs

noncomputable def dualRunLanguage (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) (t : Nat) :
    Set (Word α) :=
  grammarLanguage (dualRunRules D L r k obs e mul t) (dualRunInitial D L r k obs e mul t)

theorem dualReset_eq_on_failure (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) (t : Nat)
    (h : ¬ ((↑(D (t+1)) : Set (Word α)) ⊆ dualRunLanguage D L r k obs e mul t)) :
    dualReset D L r k obs e mul (t+1)=D (t+1) := by
  classical
  unfold dualRunLanguage dualRunRules dualRunInitial at h
  simp only [dualReset, h, if_false]

theorem dualReset_subsample (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b) (t : Nat) :
    dualReset D L r k obs e mul t ⊆ D t := by
  classical
  induction t with
  | zero => exact fun _ h => h
  | succ t ih =>
    rw [dualReset]
    split
    · exact fun _ h => hm t (t+1) (by omega) (ih h)
    · exact fun _ h => h

def DualStabilizes (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) (i : Nat) : Prop :=
  ∀ t ≥ i, dualRunRules D L r k obs e mul t=dualRunRules D L r k obs e mul i ∧
    dualRunInitial D L r k obs e mul t=dualRunInitial D L r k obs e mul i

theorem dual_run_sound (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k i : Nat) (hk : 1 ≤ k)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hD : ∀ t, (↑(D t) : Set (Word α)) ⊆ L)
    (hmono : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w ∈ L, ∃ t ≥ i+1, w ∈ D t)
    (hs : DualStabilizes D L r k obs e mul i) :
    dualRunLanguage D L r k obs e mul i=L ∧
    SoundPrefixedPoint (dualRunRules D L r k obs e mul i)
      (dualRunInitial D L r k obs e mul i) (dualCategory L obs) :=
  dual_stage_stable_sound D (dualReset D L r k obs e mul) L r k i hk obs e mul
    hnil happend hD hmono hcover (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2)
    (fun t h => dualReset_eq_on_failure D L r k obs e mul t h)

namespace BracketedDoubling

theorem dual_run_reset_nonempty {M : Type} (D : Nat → Finset (Word Letter))
    (r k i n : Nat) (hn : 0 < n)
    (obs : Word Letter → M) (e : M) (mul : M → M → M)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hL : dualRunLanguage D (deletedLanguage (n+1)) r k obs e mul i =
      deletedLanguage (n+1)) :
    (dualReset D (deletedLanguage (n+1)) r k obs e mul i).Nonempty := by
  have hsub := dualReset_subsample D (deletedLanguage (n+1)) r k obs e mul hm i
  obtain ⟨w,hw,_⟩ := observed_binary_tuple
    (↑(dualReset D (deletedLanguage (n+1)) r k obs e mul i))
    (↑(allSampleFactors (D i))) n r k hn obs e mul
    (fun _ h => hD i (hsub h)) hL
  exact ⟨w,hw⟩

theorem untyped_dual_convergence_bound (D : Nat → Finset (Word Letter))
    (n r k i : Nat) (hn : 0 < n) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w ∈ deletedLanguage (n+1), ∃ t ≥ i+1, w ∈ D t)
    (hs : DualStabilizes D (deletedLanguage (n+1)) r k
      (fun _ => ()) () (fun _ _ => ()) i) :
    ∃ w ∈ D i, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  let L := deletedLanguage (n+1)
  let obs : Word Letter → Unit := fun _ => ()
  let mul : Unit → Unit → Unit := fun _ _ => ()
  obtain ⟨hL,hSPP⟩ := dual_run_sound D L r k i hk obs () mul rfl
    (fun _ _ => rfl) hD hm hcover hs
  have hsub := dualReset_subsample D L r k obs () mul hm i
  exact untyped_dual_stage_bound (dualReset D L r k obs () mul i) (D i) n r k hn hr hk
    (fun _ h => hD i (hsub h))
    (dual_run_reset_nonempty D r k i n hn obs () mul hD hm hL) hL hSPP.1

theorem typed_dual_convergence_bound (D : Nat → Finset (Word Letter))
    (n r k i : Nat) (hn : 0 < n) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w ∈ deletedLanguage (n+1), ∃ t ≥ i+1, w ∈ D t)
    (hs : DualStabilizes D (deletedLanguage (n+1)) r k markObs none markMul i) :
    ∃ w ∈ D i, 3*2^n-2 ≤ w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  let L := deletedLanguage (n+1)
  obtain ⟨hL,hSPP⟩ := dual_run_sound D L r k i hk markObs none markMul rfl
    markObs_append hD hm hcover hs
  have hsub := dualReset_subsample D L r k markObs none markMul hm i
  exact typed_dual_stage_bound (dualReset D L r k markObs none markMul i) (D i) n r k hn hr hk
    (fun _ h => hD i (hsub h))
    (dual_run_reset_nonempty D r k i n hn markObs none markMul hD hm hL) hL hSPP.1

end BracketedDoubling
end KuriyamaMathlib
