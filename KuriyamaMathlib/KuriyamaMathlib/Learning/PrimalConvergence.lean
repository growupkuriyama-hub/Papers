import KuriyamaMathlib.Learning.FullReconstruction
import KuriyamaMathlib.Families.MarkObservation
import KuriyamaMathlib.Learning.PrimalStageBound

/-! Reset recurrence for the finite-label primal learner. Language
stability implies no subsequent reset: any failed inclusion would
force a literal rule for the missing positive datum. After this
fact, comparison of rules needs no transport across different
nonterminal types. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u z
variable {α : Type u} {M : Type z} [DecidableEq α]

noncomputable def primalReset
    (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) :
    Nat → Finset (Word α)
  | 0 => D 0
  | t+1 => by
    classical
    let old := primalReset D L r k obs e mul t
    exact if (↑(D (t+1)) : Set (Word α)) ⊆ grammarLanguage
      (PrimalStageRules old (ContextsOf (↑(D t))) L r k obs e mul)
      (primalStageInitial old L k obs)
      then old else D (t+1)

noncomputable def primalRunLanguage (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r k : Nat) (obs : Word α → M)
    (e : M) (mul : M → M → M) (t : Nat) : Set (Word α) :=
  grammarLanguage
    (PrimalStageRules (primalReset D L r k obs e mul t) (ContextsOf (↑(D t))) L r k obs e mul)
    (primalStageInitial (primalReset D L r k obs e mul t) L k obs)

theorem primalReset_eq_on_failure (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) (t : Nat)
    (h : ¬ ((↑(D (t+1)) : Set (Word α)) ⊆ primalRunLanguage D L r k obs e mul t)) :
    primalReset D L r k obs e mul (t+1)=D (t+1) := by
  classical
  unfold primalRunLanguage at h
  simp only [primalReset,h,if_false]

theorem primalReset_eq_on_success (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) (t : Nat)
    (h : (↑(D (t+1)) : Set (Word α)) ⊆ primalRunLanguage D L r k obs e mul t) :
    primalReset D L r k obs e mul (t+1)=primalReset D L r k obs e mul t := by
  classical
  unfold primalRunLanguage at h
  simp only [primalReset,h,if_true]

theorem primalReset_subsample (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b) (t : Nat) :
    primalReset D L r k obs e mul t ⊆ D t := by
  classical
  induction t with
  | zero => exact fun _ h => h
  | succ t ih =>
    rw [primalReset]
    split
    · exact fun _ h => hm t (t+1) (by omega) (ih h)
    · exact fun _ h => h

theorem primal_context_tests_mono (D : Nat → Finset (Word α))
    (hm : ∀ a b, a ≤ b → D a ⊆ D b) :
    Monotone (fun t => ContextsOf (↑(D t) : Set (Word α))) := by
  intro a b hab c hc
  obtain ⟨w,hw⟩ := hc
  exact ⟨w,hm a b hab hw⟩

theorem primal_context_tests_exhaust (D : Nat → Finset (Word α)) (L : Set (Word α))
    (hcover : ∀ w ∈ L, ∃ t, w ∈ D t) :
    ∀ c ∈ ContextsOf L, ∃ t, c ∈ ContextsOf (↑(D t) : Set (Word α)) := by
  intro c hc
  obtain ⟨w,hw⟩ := hc
  obtain ⟨t,ht⟩ := hcover _ hw
  exact ⟨t,w,ht⟩

theorem primal_run_reset_covers (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (hk : 1 ≤ k) (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hD : ∀ t, (↑(D t) : Set (Word α)) ⊆ L) (t : Nat)
    (hbad : ¬ ((↑(D (t+1)) : Set (Word α)) ⊆ primalRunLanguage D L r k obs e mul t)) :
    (↑(D (t+1)) : Set (Word α)) ⊆ primalRunLanguage D L r k obs e mul (t+1) := by
  unfold primalRunLanguage
  rw [primalReset_eq_on_failure D L r k obs e mul t hbad]
  exact reset_primal_covers _ _ L r k hk (hD _) obs e mul hnil happend

theorem primal_no_reset_after_stability (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r k i : Nat) (hk : 1 ≤ k)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hD : ∀ t, (↑(D t) : Set (Word α)) ⊆ L)
    (hs : ∀ t ≥ i, primalRunLanguage D L r k obs e mul t =
      primalRunLanguage D L r k obs e mul i) :
    ∀ t ≥ i, primalReset D L r k obs e mul t=primalReset D L r k obs e mul i := by
  intro t ht
  induction t with
  | zero =>
    have hi : i=0 := by omega
    subst i
    rfl
  | succ t ih =>
    by_cases he : t+1=i
    · rw [he]
    · have hi : i ≤ t := by omega
      have hgood : (↑(D (t+1)) : Set (Word α)) ⊆ primalRunLanguage D L r k obs e mul t := by
        by_contra hbad
        have hh := primal_run_reset_covers D L r k hk obs e mul hnil happend hD t hbad
        rw [hs (t+1) ht,← hs t hi] at hh
        exact hbad hh
      rw [primalReset_eq_on_success D L r k obs e mul t hgood,ih hi]

/-- Predicate stability expressed without comparing dependent label
types: language equality, and rule equality whenever reset samples
agree. This avoids requiring a fixed reset as an extra hypothesis. -/
def PrimalStabilizes (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) (i : Nat) : Prop :=
  (∀ t ≥ i, primalRunLanguage D L r k obs e mul t =
      primalRunLanguage D L r k obs e mul i) ∧
  (∀ t ≥ i, primalReset D L r k obs e mul t=primalReset D L r k obs e mul i →
    PrimalStageRules (primalReset D L r k obs e mul i) (ContextsOf (↑(D t))) L r k obs e mul =
    PrimalStageRules (primalReset D L r k obs e mul i) (ContextsOf (↑(D i))) L r k obs e mul)

theorem primal_run_sound (D : Nat → Finset (Word α)) (L : Set (Word α))
    (r k i : Nat) (hk : 1 ≤ k)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hD : ∀ t, (↑(D t) : Set (Word α)) ⊆ L)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w ∈ L, ∃ t ≥ i+1, w ∈ D t)
    (hs : PrimalStabilizes D L r k obs e mul i) :
    let B := primalReset D L r k obs e mul i
    let R := PrimalStageRules B (ContextsOf (↑(D i))) L r k obs e mul
    let I := primalStageInitial B L k obs
    grammarLanguage R I=L ∧
    SoundPrefixedPoint R I (fun A => closure L (↑(primalKernel A))) ∧
    SoundPrefixedPoint R I (fun A => typedClosure L (↑(primalKernel A)) obs (primalType A)) := by
  dsimp only
  have hfixed := primal_no_reset_after_stability D L r k i hk obs e mul hnil happend hD hs.1
  have hcomplete : L ⊆ primalRunLanguage D L r k obs e mul i :=
    stable_reset_coverage L (fun t => ↑(D t)) (primalRunLanguage D L r k obs e mul) i
      hcover hs.1 (fun t h => primal_run_reset_covers D L r k hk obs e mul hnil happend hD t h)
  exact primal_stage_stable_sound (primalReset D L r k obs e mul i) L
    (fun t => ContextsOf (↑(D t))) r k i obs e mul hnil happend
    (primal_context_tests_mono D hm)
    (primal_context_tests_exhaust D L (fun w hw => by
      obtain ⟨t,_,ht⟩ := hcover w hw
      exact ⟨t,ht⟩))
    (fun t ht => hs.2 t ht (hfixed t ht)) hcomplete

namespace BracketedDoubling
open Letter

theorem primal_convergence_bound {M : Type*}
    (D : Nat → Finset (Word Letter)) (n r k i : Nat)
    (hn : 2 ≤ n) (hk : 1 ≤ k)
    (obs : Word Letter → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage n)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w ∈ deletedLanguage n, ∃ t ≥ i+1, w ∈ D t)
    (hs : PrimalStabilizes D (deletedLanguage n) r k obs e mul i) :
    3*2^n-n-5 ≤ (2*r+1)*(sampleSize (D i))^(2*k+2) := by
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
  exact primal_candidate_stage_bound B (D i) J obs e mul hnil happend
    n r k hn (by omega) hb hL hSPP

end BracketedDoubling

end KuriyamaMathlib
