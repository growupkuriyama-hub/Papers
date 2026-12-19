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

/-- All targets share the same learner, also when the empty-language
convention is included in the quantifier. -/
theorem dec19_locking_all_quantifiers [Nonempty S] [Encodable (Word A)]
    (s : PosWord A →ₙ* S) {f h : Nat} (hf : 0 < f) (hfh : f ≤ h)
    (onto : Function.Surjective s) :
    ∃ c d : Nat,
      (∃ (H : Type) (hyp : List (Word A) → H) (lang : H → Set (Word A)),
        ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : Nat) (e : Bool),
          Admitted s G T f h →
            TxtExOn hyp lang (withEmpty G.lang e) ∧
              ∃ l, SemanticLock hyp lang (withEmpty G.lang e) l ∧
                seqCost l ≤ c * (G.g + T + 1)^d) ↔
      (2 ≤ h ∨ RestrictedFibreCondition Set.univ s) := by
  apply fixBound
  constructor
  · rintro ⟨c, d, H, hyp, lang, hp⟩
    exact (evidence_boundary s hf hfh onto).2.2.1.mp
      ⟨H, hyp, lang, c, d, fun G T e ha _ => hp G T e ha⟩
  · intro good
    obtain ⟨op, hV, c, d, hData⟩ := positive_operators s hf hfh onto good
    refine ⟨2*c, d, op.H, OperatorTexts.hypothesis op.build op.lang op.accepts op.correct,
      op.lang, ?_⟩
    intro N _ G T e hAdm
    obtain ⟨F, hChar, hCost⟩ := hData G T e hAdm
    have hSub := withEmpty_promised s e hAdm.2.2.2.2.2
    have hEmpty : (∅ : Set (Word A)) ∈ {L : Set (Word A) | SubUpTo s L h} := by
      intro d _ _ x y _ hs
      obtain ⟨E, hE, _⟩ := hs
      exact (show False from hE).elim
    refine ⟨OperatorTexts.identifies _ _ _ _ hV hSub hChar, ?_⟩
    by_cases hNE : (withEmpty G.lang e).Nonempty
    · obtain ⟨a, ha, _, hLock, hS⟩ := OperatorTexts.cheapest_repeat op.build op.lang
        op.accepts op.correct hV hEmpty hNE hChar (fun w => w.length + 1)
      refine ⟨F.toList ++ [a], hLock, ?_⟩
      change (List.map (fun w => w.length + 1) (F.toList ++ [a])).sum ≤ _
      rw [hS, Nat.mul_assoc, Nat.two_mul]
      have hOne : a.length + 1 ≤ cost F := Finset.single_le_sum
        (f := fun w : Word A => w.length + 1) (fun _ _ => Nat.zero_le _) ha
      exact Nat.add_le_add hCost (hOne.trans hCost)
    · rw [Set.not_nonempty_iff_eq_empty.mp hNE]
      have hi := OperatorTexts.empty_target_initial_exact op.build op.lang op.accepts op.correct hV hEmpty
      refine ⟨[], ⟨by simp, hi, ?_⟩, Nat.zero_le _⟩
      intro l hl
      cases l with
      | nil => exact hi
      | cons x xs => exact (hl x List.mem_cons_self).elim

#print axioms dec19_locking_all_quantifiers
#print axioms dec19_representative_quantifiers
#print axioms dec19_locking_quantifiers
#print axioms dec19_characteristic_quantifiers
#print axioms dec19_forcing_quantifiers

end P13.MainEvidence
