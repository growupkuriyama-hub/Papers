import KuriyamaMathlib.CFG.LeastSemantics
import KuriyamaMathlib.Distribution.DeletionCapture

/-! A reaching context is a path of actual rules with all off-path
siblings instantiated by least-generated terminal yields.
This models a single distinguished nonterminal occurrence. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v
variable {α : Type u} {N : Type v}

inductive ReachingContext (R : MixedRules N α) (I : Set N) :
    N → Word α → Word α → Prop
  | root (A : N) (hA : A ∈ I) : ReachingContext R I A [] []
  | child (A B : N) (p q l r : Word α)
      (pre post : List (MixedSymbol N α))
      (hp : ReachingContext R I A p q)
      (hrule : R A (pre ++ Sum.inl B :: post))
      (hl : RhsRealizes (LeastClosedLanguage R) pre l)
      (hr : RhsRealizes (LeastClosedLanguage R) post r) :
      ReachingContext R I B (p ++ l) (r ++ q)

theorem reaching_context_sound (R : MixedRules N α) (I : Set N)
    (X : N → Set (Word α)) (hX : SoundPrefixedPoint R I X)
    {B : N} {p q : Word α} (h : ReachingContext R I B p q) :
    ∀ x ∈ X B, p ++ x ++ q ∈ grammarLanguage R I := by
  have hs := (spp_iff R I X).mp hX
  induction h with
  | root A hA =>
    intro x hx
    simpa using hs.2 A hA hx
  | child A B p q l r pre post hp hrule hl hr ih =>
    intro x hx
    have hpre : RhsRealizes X pre l := rhsRealizes_mono (leastClosed_subset R hs.1) hl
    have hpost : RhsRealizes X post r := rhsRealizes_mono (leastClosed_subset R hs.1) hr
    have htail : RhsRealizes X (Sum.inl B :: post) (x ++ r) :=
      ⟨x, r, rfl, hx, hpost⟩
    have hw : l ++ (x ++ r) ∈ X A :=
      hs.1 A ⟨pre ++ Sum.inl B :: post, hrule,
        rhs_realizes_append X pre (Sum.inl B :: post) l (x ++ r) hpre htail⟩
    simpa only [List.append_assoc] using ih (l ++ (x ++ r)) hw

/-- Paper 09 lem:capture for a reachable yield occurrence, with the
grammar's SPP and the actual occurrence split as hypotheses. -/
theorem grammar_kernel_capture (R : MixedRules N α) (I : Set N)
    (K : N → Set (Word α)) (hK : SoundPrefixedPoint R I
      (fun A => closure (grammarLanguage R I) (K A)))
    (prefix T T₀ p x q₀ : Word α) (B : N)
    (hc : CaptureCondition (grammarLanguage R I) prefix T T₀)
    (hsplit : p ++ x ++ q₀ = prefix)
    (hreach : ReachingContext R I B p (q₀ ++ T))
    (hx : x ∈ LeastClosedLanguage R B) :
    x ∈ K B := by
  apply kernel_capture (grammarLanguage R I) (K B) prefix T T₀ p x q₀ hc hsplit
  · exact leastClosed_subset R hK.1 B hx
  · intro e he
    have h := reaching_context_sound R I _ hK hreach e
      (subset_closure (grammarLanguage R I) (K B) he)
    simpa only [List.append_assoc] using h

end KuriyamaMathlib
