import KuriyamaMathlib.Learning.ExtendedTheorem8Interface

/-! Combine the short normalized initial datum with the actual-run
exponential lower bound. The cardinality guarantee in the published
(d-dagger-prime) is not an axiom here. Any additional data that suffice
for stabilization must include a long word if no other data are given. -/
namespace KuriyamaMathlib.BracketedDoubling
open LeanCfgProject.TCS1
open Letter
open ExtendedExpr

theorem quadratic_lt_exponential_data (n : Nat) (hn : 4 ≤ n) :
    (n+2)^2 < 3*2^n-2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 4 ≤ n
    · have hi := ih h
      have hg : (n+1+2)^2 < 2*(n+2)^2 := by nlinarith
      rw [pow_succ 2 n]
      omega
    · have he : n=3 := by omega
      subst n
      decide

theorem extended_short_start_long_additional
    (binaryFirst : Bool) (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (horder : if binaryFirst then ¬ lt unaryOpen binaryOpen else ¬ lt binaryOpen unaryOpen)
    (hWF : WellFounded (atomPairOrder lt))
    (n : Nat) (hn : 4 ≤ n) (Γ : Set (ExtendedOp Letter))
    (hinter : ExtendedOp.inter ∈ Γ) (hcompl : ExtendedOp.compl ∈ Γ)
    (hempty : ExtendedOp.empty ∈ Γ) (hconcat : ExtendedOp.concat ∈ Γ)
    (hletter : ExtendedOp.letter unaryOpen ∈ Γ)
    (b r s : Nat) (hb : 8 ≤ b) (hr : 2 ≤ r) (hs : 1 ≤ s) :
    ∃ d∈deletedLanguage (n+1), d.length≤(n+2)^2 ∧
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
  obtain ⟨d,hd,hlen,_,hspp,_,_,hlabels⟩ := extended_theorem8_hypotheses binaryFirst lt hirr horder
    n (by omega) Γ hinter hcompl hempty hconcat hletter b r s hb hr hs
  refine ⟨d,hd,hlen,hspp,hlabels,?_⟩
  intro D hinit hD hm hc
  have hne : ∀ t, (D t).Nonempty := by
    intro t
    refine ⟨d,hm 0 t (Nat.zero_le _) ?_⟩
    rw [hinit]
    simp
  refine ⟨extended_deleted_run_stabilizes D (n+1) r s b Γ (atomPairOrder lt) hD hm hc,?_⟩
  intro i hi
  exact extended_run_additional_long D d n r s b i hr hs Γ (atomPairOrder lt) hWF
    hD hne hm hc hinit (lt_of_le_of_lt hlen (quadratic_lt_exponential_data n hn)) hi

/-- The finite pool of additional examples is arbitrary; if it contains
all post-initial data at a stabilized stage, at least one is long. -/
theorem extended_additional_pool_bound
    (D : Nat → Finset (Word Letter)) (d : Word Letter)
    (extra : Finset (Word Letter)) (n r s k i : Nat)
    (hr : 2 ≤ r) (hs : 1 ≤ s)
    (Γ : Set (ExtendedOp Letter))
    (lt : Context Letter → Context Letter → Prop) (hWF : WellFounded lt)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hne : ∀ t, (D t).Nonempty)
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w∈deletedLanguage (n+1), ∃ t, w∈D t)
    (hinit : D 0={d}) (hshort : d.length < 3*2^n-2)
    (hstable : ExtendedStabilizes D (deletedLanguage (n+1)) r s k i Γ lt)
    (hpool : D i ⊆ D 0 ∪ extra) :
    ∃ w∈extra, 3*2^n-2≤w.length := by
  obtain ⟨w,hw,hnot,hlen,_,_,_⟩ := extended_run_additional_long D d n r s k i hr hs Γ lt hWF
    hD hne hm hc hinit hshort hstable
  exact ⟨w,(Finset.mem_union.mp (hpool hw)).resolve_left hnot,hlen⟩

end KuriyamaMathlib.BracketedDoubling
