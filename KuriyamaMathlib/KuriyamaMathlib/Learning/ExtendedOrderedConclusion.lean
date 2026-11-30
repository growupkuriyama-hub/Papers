import KuriyamaMathlib.Learning.ExtendedAdditionalData
import KuriyamaMathlib.Learning.ExtendedAtomOrder

/-! Discharge the explicit context well-foundedness and opening-letter
case assumptions from the strict total order on the alphabet. The
source's cardinality guarantee is not an axiom of this library. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
open ExtendedExpr

theorem extended_short_start_long_additional_strict_order
    (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htotal : ∀ a b, lt a b ∨ a=b ∨ lt b a)
    (n : Nat) (hn : 4 ≤ n) (Γ : Set (ExtendedOp Letter))
    (hinter : ExtendedOp.inter ∈ Γ) (hcompl : ExtendedOp.compl ∈ Γ)
    (hempty : ExtendedOp.empty ∈ Γ) (hconcat : ExtendedOp.concat ∈ Γ)
    (hletter : ExtendedOp.letter unaryOpen ∈ Γ)
    (b r s : Nat) (hb : 8 ≤ b) (hr : 2 ≤ r) (hs : 1 ≤ s) :
    ∃ (binaryFirst : Bool) (d : Word Letter), d∈deletedLanguage (n+1) ∧ d.length≤(n+2)^2 ∧
      (if binaryFirst then ¬ lt unaryOpen binaryOpen else ¬ lt binaryOpen unaryOpen) ∧
      SoundPrefixedPoint (markRules (n+1)) {markedStart n}
        (fun A => denote (deletedLanguage (n+1)) (sourceMarkedExpr binaryFirst n A)) ∧
      (∀ A : MarkNT (n+1),
        sourceMarkedExpr binaryFirst n A ∈ labels (ContextsOf ({d} : Set (Word Letter))) Γ b ∧
        globallyMinimalAtom (deletedLanguage (n+1)) lt (normalizedFrame binaryFirst (n+1) (markLevel A))) ∧
      ∀ (D : Nat → Finset (Word Letter)),
        D 0={d} →
        (∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1)) →
        (∀ a b, a ≤ b → D a ⊆ D b) →
        (∀ w∈deletedLanguage (n+1), ∃ t, w∈D t) →
        (∃ i, ExtendedStabilizes D (deletedLanguage (n+1)) r s b i Γ (atomPairOrder lt)) ∧
        ∀ i, ExtendedStabilizes D (deletedLanguage (n+1)) r s b i Γ (atomPairOrder lt) →
          ∃ w∈D i, w∉D 0 ∧ 3*2^n-2≤w.length ∧ ∃ p q, w=p++cleanWord n++q := by
  obtain ⟨binaryFirst,horder,hWF⟩ := atomPairOrder_choose_case lt hirr htrans
  obtain ⟨d,hd,hlen,hspp,hl,hD⟩ := extended_short_start_long_additional binaryFirst lt
    hirr horder hWF n hn Γ hinter hcompl hempty hconcat hletter b r s hb hr hs
  exact ⟨binaryFirst,d,hd,hlen,horder,hspp,hl,hD⟩

/-- The three additional blocks of the source's nested data condition.
This implication uses a stable stage, not the source's existential
cardinality guarantee. Other interspersed data are excluded by hpool. -/
theorem extended_three_block_bound
    (D : Nat → Finset (Word Letter)) (d t : Word Letter)
    (D' D'' : Finset (Word Letter)) (n r s k i : Nat)
    (hr : 2 ≤ r) (hs : 1 ≤ s)
    (Γ : Set (ExtendedOp Letter))
    (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hD : ∀ j, (↑(D j) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w∈deletedLanguage (n+1), ∃ j, w∈D j)
    (hinit : D 0={d}) (hshort : d.length < 3*2^n-2)
    (hstable : ExtendedStabilizes D (deletedLanguage (n+1)) r s k i Γ (atomPairOrder lt))
    (hpool : D i ⊆ D 0 ∪ (D' ∪ ({t} : Finset (Word Letter)) ∪ D'')) :
    (∃ w∈D', 3*2^n-2≤w.length) ∨ 3*2^n-2≤t.length ∨
      (∃ w∈D'', 3*2^n-2≤w.length) := by
  have hne : ∀ j, (D j).Nonempty := by
    intro j
    refine ⟨d,hm 0 j (Nat.zero_le _) ?_⟩
    rw [hinit]
    simp
  obtain ⟨w,hw,hlen⟩ := extended_additional_pool_bound D d
    (D' ∪ ({t} : Finset (Word Letter)) ∪ D'') n r s k i hr hs Γ
    (atomPairOrder lt) (atomPairOrder_wf lt hirr htrans) hD hne hm hc hinit hshort hstable hpool
  rcases Finset.mem_union.mp hw with hw | hw
  · rcases Finset.mem_union.mp hw with hw | hw
    · exact Or.inl ⟨w,hw,hlen⟩
    · have he := Finset.mem_singleton.mp hw
      exact Or.inr (Or.inl (he ▸ hlen))
  · exact Or.inr (Or.inr ⟨w,hw,hlen⟩)

end KuriyamaMathlib.BracketedDoubling
