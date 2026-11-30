import KuriyamaMathlib.Learning.ExtendedRun
import KuriyamaMathlib.Learning.ExtendedNormalizedSPP

/-! Finite-target specialization of the stabilization argument.
For a finite language the complete accumulated sample eventually
becomes constant. The reset recurrence then becomes constant after
at most one further step. This does not assert correctness of the
stable grammar; that is a separate coverage theorem. -/
namespace KuriyamaMathlib
universe u
variable {α : Type} [DecidableEq α]

theorem finiteSample_eventually_constant (D : Nat → Finset (Word α))
    (L : Set (Word α)) (F : Finset (Word α)) (hF : (↑F : Set (Word α))=L)
    (hD : ∀ t, (↑(D t) : Set (Word α)) ⊆ L)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w∈L, ∃ t, w∈D t) :
    ∃ j, ∀ t ≥ j, D t=F := by
  obtain ⟨j,_,hj⟩ := finiteSample_factors_eventually D F 0 hm
    (fun w hw => hc w (hF ▸ hw))
  refine ⟨j,?_⟩
  intro t ht
  apply Finset.Subset.antisymm
  · intro w hw
    have h := hD t hw
    change w∈(↑F : Set (Word α))
    rw [hF]
    exact h
  · exact hj.trans (hm j t ht)

theorem extended_finite_run_stabilizes (D : Nat → Finset (Word α))
    (L : Set (Word α)) (F : Finset (Word α)) (hF : (↑F : Set (Word α))=L)
    (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hD : ∀ t, (↑(D t) : Set (Word α)) ⊆ L)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w∈L, ∃ t, w∈D t) :
    ∃ i, ExtendedStabilizes D L r s k i Γ lt := by
  classical
  obtain ⟨j,hj⟩ := finiteSample_eventually_constant D L F hF hD hm hc
  let reset := extendedReset D L r s k Γ lt
  have hstep : ∀ t, reset (t+1)=
      if (↑(D (t+1)) : Set (Word α)) ⊆
        extendedGrammar L (ContextsOf (↑(reset t))) (D t) r s k Γ lt
      then reset t else D (t+1) := by
    intro t
    rfl
  have hfixed : ∃ i ≥ j, ∀ t ≥ i, reset t=reset i := by
    by_cases h : (↑F : Set (Word α)) ⊆
      extendedGrammar L (ContextsOf (↑(reset j))) F r s k Γ lt
    · refine ⟨j,le_rfl,?_⟩
      intro t ht
      induction t with
      | zero =>
        have he : j=0 := by omega
        rw [he]
      | succ t ih =>
        by_cases he : t+1=j
        · rw [he]
        · have ht' : j≤t := by omega
          rw [hstep t,hj t ht',hj (t+1) ht,ih ht',if_pos h]
    · have hnext : reset (j+1)=F := by
        rw [hstep j,hj j le_rfl,hj (j+1) (by omega),if_neg h]
      refine ⟨j+1,by omega,?_⟩
      intro t ht
      apply Finset.Subset.antisymm
      · rw [hnext,← hj t (by omega)]
        exact extendedReset_subsample D L r s k Γ lt hm t
      · exact extendedReset_monotone D L r s k Γ lt hm ht
  obtain ⟨i,hi,hr⟩ := hfixed
  refine ⟨i,?_⟩
  intro t ht
  have he : D t=D i := (hj t (hi.trans ht)).trans (hj i hi).symm
  have hn : extendedRunLabels D L r s k Γ lt t =
      extendedRunLabels D L r s k Γ lt i := by
    unfold extendedRunLabels
    change extendedLabels L (ContextsOf (↑(reset t))) (D t) r s k Γ lt =
      extendedLabels L (ContextsOf (↑(reset i))) (D i) r s k Γ lt
    rw [hr t ht,he]
  exact ⟨hn,by unfold extendedRunRules; rw [hn,he]⟩

namespace BracketedDoubling

theorem extended_deleted_run_stabilizes (D : Nat → Finset (Word Letter))
    (n r s k : Nat) (Γ : Set (ExtendedOp Letter))
    (lt : Context Letter → Context Letter → Prop)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage n)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w∈deletedLanguage n, ∃ t, w∈D t) :
    ∃ i, ExtendedStabilizes D (deletedLanguage n) r s k i Γ lt := by
  obtain ⟨F,hF⟩ := deletedWords_finite n
  exact extended_finite_run_stabilizes D _ F hF r s k Γ lt hD hm hc

/-- If the short initial datum is already present, a stable run
cannot avoid a long additional datum once the bounds separate. -/
theorem extended_run_additional_long (D : Nat → Finset (Word Letter))
    (d : Word Letter) (n r s k i : Nat) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (Γ : Set (ExtendedOp Letter))
    (lt : Context Letter → Context Letter → Prop) (hWF : WellFounded lt)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hne : ∀ t, (D t).Nonempty)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w∈deletedLanguage (n+1), ∃ t, w∈D t)
    (hinit : D 0={d}) (hshort : d.length<3*2^n-2)
    (hstable : ExtendedStabilizes D (deletedLanguage (n+1)) r s k i Γ lt) :
    ∃ w∈D i, w∉D 0 ∧ 3*2^n-2≤w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  obtain ⟨w,hw,hlen,p,q,he⟩ := extended_run_data_bound_finite D n r s k i hr hs Γ lt
    hWF hD hne hm hc hstable
  refine ⟨w,hw,?_,hlen,p,q,he⟩
  intro h
  rw [hinit] at h
  have he' : w=d := Finset.mem_singleton.mp h
  rw [he'] at hlen
  omega

end BracketedDoubling
end KuriyamaMathlib
