import KuriyamaMathlib.Learning.ExtendedStableAtoms

/-! Algorithm 3, indexed from the first positive datum (stage zero
here corresponds to stage one in the source). The empty initial
grammar forces the first reset. Subsequent stages retain J exactly
when the accumulated sample is covered by the previous grammar. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u
variable {α : Type u} [DecidableEq α]

def extendedLabels (L : Set (Word α)) (J : Set (Context α))
    (D : Finset (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) :=
  ExtendedExpr.labels (queryRepresentatives L J
    (extendedTestDomain (↑(allSampleFactors D)) s r) lt) Γ k

def extendedGrammar (L : Set (Word α)) (J : Set (Context α))
    (D : Finset (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) : Set (Word α) :=
  grammarLanguage
    (ExtendedStageRules (extendedLabels L J D r s k Γ lt)
      (↑(allSampleFactors D)) (ExtendedExpr.denote L) r s)
    {ExtendedExpr.atom ([],[])}

noncomputable def extendedReset (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) : Nat → Finset (Word α)
  | 0 => D 0
  | t+1 => by
    classical
    let old := extendedReset D L r s k Γ lt t
    exact if (↑(D (t+1)) : Set (Word α)) ⊆
      extendedGrammar L (ContextsOf (↑old)) (D t) r s k Γ lt
      then old else D (t+1)

theorem extendedReset_subsample (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b) (t : Nat) :
    extendedReset D L r s k Γ lt t ⊆ D t := by
  classical
  induction t with
  | zero => exact fun _ h => h
  | succ t ih =>
    rw [extendedReset]
    split
    · exact fun _ h => hm t (t+1) (by omega) (ih h)
    · exact fun _ h => h

theorem extendedReset_nonempty (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop)
    (hD : ∀ t, (D t).Nonempty) (t : Nat) :
    (extendedReset D L r s k Γ lt t).Nonempty := by
  classical
  induction t with
  | zero => exact hD 0
  | succ t ih =>
    rw [extendedReset]
    split
    · exact ih
    · exact hD (t+1)

theorem extendedReset_fixed_of_coverage (D : Nat → Finset (Word α))
    (L : Set (Word α)) (r s k : Nat) (Γ : Set (ExtendedOp α))
    (lt : Context α → Context α → Prop) (i : Nat)
    (hcover : ∀ t ≥ i, (↑(D (t+1)) : Set (Word α)) ⊆
      extendedGrammar L (ContextsOf (↑(extendedReset D L r s k Γ lt t)))
        (D t) r s k Γ lt) :
    ∀ t ≥ i, extendedReset D L r s k Γ lt t =
      extendedReset D L r s k Γ lt i := by
  classical
  intro t ht
  induction t with
  | zero => have hi : i=0 := by omega
            subst i
            rfl
  | succ t ih =>
    by_cases he : t+1=i
    · rw [he]
    · have ht' : i≤t := by omega
      rw [extendedReset]
      simp only [hcover t ht',if_true]
      exact ih ht'

end KuriyamaMathlib
