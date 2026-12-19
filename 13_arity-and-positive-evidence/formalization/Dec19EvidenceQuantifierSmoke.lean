import P13.MainEvidenceBoundary

/-! The current theorem fixes one uniform numerical bound before all
presentations, separately for each evidence notion. -/
namespace P13.MainEvidence

open P11 P11.FixedTyping P13.Lower P13.TupleContext P13.Completion P13.Observation P13.MCFG
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type} {S : Type*} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]

local instance dec19EvidenceWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList = v.toList) FreeMonoid.toList.injective.eq_iff

private theorem fixBound {P : Nat → Nat → Prop} {F : Prop}
    (h : (∃ c d, P c d) ↔ F) : ∃ c d, P c d ↔ F := by
  classical
  by_cases yes : F
  · obtain ⟨c, d, hp⟩ := h.mpr yes
    exact ⟨c, d, fun _ => yes, fun _ => hp⟩
  · exact ⟨1, 0, fun hp => h.mp ⟨1, 0, hp⟩, fun hf => (yes hf).elim⟩

/-- Part (b) with its printed order: the bound and the operator are
uniform across all presentations. No target promise on hypotheses. -/
theorem dec19_characteristic_quantifiers [Nonempty S] [Encodable (Word A)]
    (s : PosWord A →ₙ* S) {f h : Nat} (hf : 0 < f) (hfh : f ≤ h)
    (onto : Function.Surjective s) :
    ∃ c d : Nat,
      (∃ op : Operator A,
        ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : Nat) (e : Bool),
          Admitted s G T f h → ∃ F : Finset (Word A),
            OperatorTexts.Characteristic op.build op.lang (withEmpty G.lang e) F ∧
              cost F ≤ c * (G.g + T + 1)^d) ↔
      (2 ≤ h ∨ RestrictedFibreCondition Set.univ s) := by
  apply fixBound
  have hb := (evidence_boundary s hf hfh onto).2.1
  refine ⟨?_, ?_⟩
  · rintro ⟨c, d, op, hp⟩
    exact hb.mp ⟨op, c, d, hp⟩
  · intro good
    obtain ⟨op, c, d, hp⟩ := hb.mpr good
    exact ⟨c, d, op, hp⟩

/-- Part (d) quantifies over the entire comparison promise; the
containing language need not have a presentation. -/
theorem dec19_forcing_quantifiers [Nonempty S] [Encodable (Word A)]
    (s : PosWord A →ₙ* S) {f h : Nat} (hf : 0 < f) (hfh : f ≤ h)
    (onto : Function.Surjective s) :
    ∃ c d : Nat,
      (∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : Nat) (e : Bool),
        Admitted s G T f h → ∃ F : Finset (Word A),
          (F : Set (Word A)) ⊆ withEmpty G.lang e ∧ cost F ≤ c * (G.g + T + 1)^d ∧
          ∀ L : Set (Word A), SubUpTo s L h → (F : Set (Word A)) ⊆ L →
            withEmpty G.lang e ⊆ L) ↔
      (2 ≤ h ∨ RestrictedFibreCondition Set.univ s) :=
  fixBound (evidence_boundary s hf hfh onto).2.2.2

/-- Part (a) does not require the representative to be a grammar yield. -/
theorem dec19_representative_quantifiers [Nonempty S] [Encodable (Word A)]
    (s : PosWord A →ₙ* S) {f h : Nat} (hf : 0 < f) (hfh : f ≤ h)
    (onto : Function.Surjective s) :
    ∃ c d : Nat,
      (∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : Nat),
        Admitted s G T f h → ∀ (X : N) (types : Fin (G.grammar.fan X) → S),
        (∃ t : MCFG.Tree G.grammar X, type s t.eval = types) →
        ∃ y : Tuple A (G.grammar.fan X), type s y = types ∧
          totalLength y ≤ c * (G.g + T + 1)^d ∧
          ∀ t : MCFG.Tree G.grammar X, type s t.eval = types → typedEquiv s G.lang t.eval y) ↔
      (2 ≤ h ∨ RestrictedFibreCondition Set.univ s) :=
  fixBound (evidence_boundary s hf hfh onto).1

/-- Part (c) with its single learner, including constancy of the grammar
on each text rather than merely semantic convergence. For the empty
target, see the separate empty-initial-lock check. -/
theorem dec19_locking_quantifiers [Nonempty S] [Encodable (Word A)]
    (s : PosWord A →ₙ* S) {f h : Nat} (hf : 0 < f) (hfh : f ≤ h)
    (onto : Function.Surjective s) :
    ∃ c d : Nat,
      (∃ (H : Type) (hyp : List (Word A) → H) (lang : H → Set (Word A)),
        ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : Nat) (e : Bool),
          Admitted s G T f h → (withEmpty G.lang e).Nonempty →
            TxtExOn hyp lang (withEmpty G.lang e) ∧
              ∃ l, SemanticLock hyp lang (withEmpty G.lang e) l ∧
                seqCost l ≤ c * (G.g + T + 1)^d) ↔
      (2 ≤ h ∨ RestrictedFibreCondition Set.univ s) := by
  apply fixBound
  have hb := (evidence_boundary s hf hfh onto).2.2.1
  refine ⟨?_, ?_⟩
  · rintro ⟨c, d, H, hyp, lang, hp⟩
    exact hb.mp ⟨H, hyp, lang, c, d, hp⟩
  · intro good
    obtain ⟨H, hyp, lang, c, d, hp⟩ := hb.mpr good
    exact ⟨c, d, H, hyp, lang, hp⟩

#print axioms dec19_representative_quantifiers
#print axioms dec19_locking_quantifiers
#print axioms dec19_characteristic_quantifiers
#print axioms dec19_forcing_quantifiers

end P13.MainEvidence
