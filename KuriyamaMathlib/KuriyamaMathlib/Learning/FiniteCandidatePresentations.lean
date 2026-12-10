import KuriyamaMathlib.Learning.FiniteDual
import KuriyamaMathlib.Learning.PrimalCandidates

/-! Exact finite rule presentations for both candidate learners.
The same ordered-tuple length bound applies to the ambient dual
generator. Erasure of supported labels preserves lengths and types. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v z
variable {α : Type u} {N : Type v} {M : Type z}

theorem rhsType_supportErase {P : N → Prop}
    (obs : Word α → M) (τ : N → M) (e : M) (mul : M → M → M)
    (rhs : List (MixedSymbol (SupportedNT P) α)) :
    rhsType obs τ e mul (rhs.map supportErase) =
      rhsType obs (fun A : SupportedNT P => τ A.val) e mul rhs := by
  induction rhs with
  | nil => rfl
  | cons s rhs ih =>
    cases s <;> simp only [List.map_cons,supportErase,rhsType,ih]

variable [DecidableEq α]

theorem dualStage_rhs_length (D : Finset (Word α)) (E L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M)
    (A : DualLabel α M) (rhs : List (MixedSymbol (DualLabel α M) α))
    (hr : DualStageRules (↑D) E L r k obs e mul A rhs) :
    rhs.length ≤ sampleSize D+r := by
  obtain ⟨parts,last,hp,he,w,hw,hocc⟩ := hr.1.2.2.2
  have hlen := tupleOccurs_total_length hocc
  have hcharge := sample_word_charge D w hw
  rw [he,tupleRhs_total_length]
  omega

theorem finiteDual_rhs_length (D : Finset (Word α)) (E L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M)
    (A : DualNT D k M) (rhs : List (MixedSymbol (DualNT D k M) α))
    (hr : finiteDualRules D E L r k obs e mul A rhs) :
    rhs.length ≤ sampleSize D+r := by
  have h := dualStage_rhs_length D E L r k obs e mul A.val (rhs.map supportErase) hr
  simpa only [List.length_map] using h

theorem finiteDual_typed (D : Finset (Word α)) (E L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y)) :
    RuleFiberConsistent (finiteDualRules D E L r k obs e mul) obs
      (fun A : DualNT D k M => A.val.2) := by
  apply ruleFiberConsistent_of_types _ obs _ e mul hnil happend
  intro A rhs hr
  have h : DualStageRules (↑D) E L r k obs e mul A.val (rhs.map supportErase) := hr
  exact h.1.2.2.1.trans (rhsType_supportErase obs Prod.snd e mul rhs)

theorem finiteDual_presentation [Fintype α] [Fintype M]
    (D : Finset (Word α)) (E L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) :
    FiniteRulePresentation (finiteDualRules D E L r k obs e mul) :=
  finiteRulePresentation_of_rhs_bound _ (sampleSize D+r)
    (finiteDual_rhs_length D E L r k obs e mul)

theorem primalStage_presentation [Fintype α]
    (D : Finset (Word α)) (J : Set (Context α)) (L : Set (Word α))
    (r k : Nat) (obs : Word α → M) (e : M) (mul : M → M → M) :
    FiniteRulePresentation (PrimalStageRules D J L r k obs e mul) :=
  finiteRulePresentation_of_rhs_bound _ (sampleSize D+r)
    (primalStage_rhs_length D J L r k obs e mul)

end KuriyamaMathlib
