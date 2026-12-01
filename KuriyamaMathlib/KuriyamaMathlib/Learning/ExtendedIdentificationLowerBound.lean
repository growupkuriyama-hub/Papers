import KuriyamaMathlib.Learning.ExtendedDeletedIdentification
import KuriyamaMathlib.Learning.ExtendedOrderedConclusion

/-! Joint finite-family identification and necessary long additional
datum, using only internal Lean theorems. This does not assert the
external polynomial-cardinality guarantee for additional data. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
open ExtendedExpr

theorem extended_short_start_identifies_long_additional
    (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htotal : ∀ a b, lt a b ∨ a=b ∨ lt b a)
    (n : Nat) (hn : 4 ≤ n) (Γ : Set (ExtendedOp Letter))
    (hinter : ExtendedOp.inter ∈ Γ) (hcompl : ExtendedOp.compl ∈ Γ)
    (hempty : ExtendedOp.empty ∈ Γ) (hconcat : ExtendedOp.concat ∈ Γ)
    (hletter : ExtendedOp.letter unaryOpen ∈ Γ)
    (b r s : Nat) (hb : 8 ≤ b) (hr : 2 ≤ r) (hs : 1 ≤ s) :
    ∃ (binaryFirst : Bool) (d : Word Letter),
      d ∈ deletedLanguage (n+1) ∧ d.length ≤ (n+2)^2 ∧
      SoundPrefixedPoint (markRules (n+1)) {markedStart n}
        (fun A => denote (deletedLanguage (n+1)) (sourceMarkedExpr binaryFirst n A)) ∧
      (∀ A : MarkNT (n+1),
        sourceMarkedExpr binaryFirst n A ∈ labels (ContextsOf ({d} : Set (Word Letter))) Γ b ∧
        globallyMinimalAtom (deletedLanguage (n+1)) lt
          (normalizedFrame binaryFirst (n+1) (markLevel A))) ∧
      ∀ (D : Nat → Finset (Word Letter)),
        D 0 = {d} →
        (∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1)) →
        (∀ a b, a ≤ b → D a ⊆ D b) →
        (∀ w ∈ deletedLanguage (n+1), ∃ t, w ∈ D t) →
        (∃ i, ExtendedStabilizes D (deletedLanguage (n+1)) r s b i Γ (atomPairOrder lt) ∧
          ∀ j ≥ i, extendedRunLanguage D (deletedLanguage (n+1)) r s b Γ (atomPairOrder lt) j =
            deletedLanguage (n+1)) ∧
        ∀ i, ExtendedStabilizes D (deletedLanguage (n+1)) r s b i Γ (atomPairOrder lt) →
          (extendedRunLanguage D (deletedLanguage (n+1)) r s b Γ (atomPairOrder lt) i =
            deletedLanguage (n+1)) ∧
          (∃ w ∈ D i, w ∉ D 0 ∧ 3*2^n-2 ≤ w.length ∧
            ∃ p q, w = p++cleanWord n++q) := by
  obtain ⟨binaryFirst,d,hd,hlen,_,hspp,hlabels,hobstruction⟩ :=
    extended_short_start_long_additional_strict_order lt hirr htrans htotal n hn Γ
      hinter hcompl hempty hconcat hletter b r s hb hr hs
  refine ⟨binaryFirst,d,hd,hlen,hspp,hlabels,?_⟩
  intro D hinit hD hm hc
  refine ⟨extended_deleted_identifies D n r s b (by omega) Γ
    hinter hcompl hempty hconcat hletter hb hr hs lt hirr htrans hD hm hc,?_⟩
  intro i hi
  exact ⟨(extended_deleted_stable_identifies D n r s b i (by omega) Γ
    hinter hcompl hempty hconcat hletter hb hr hs lt hirr htrans hD hm hc hi).1,
    (hobstruction D hinit hD hm hc).2 i hi⟩

end KuriyamaMathlib.BracketedDoubling
