import P13.DiagonalHardPair
import P13.MCFGTrimCounted
import P13.CompletionPolynomial

/-! The comparison language for the diagonal lower bound is itself a
nonempty admissible native grammar, at the same fan-out and rank cap.
This connects the semantic exclusion lemma to the presented class. -/
namespace P13.Lower
open P11 P11.FixedTyping P13.Observation P13.OriginalThickness
open P13.Completion WitnessGrammar SourceParser MCFG FreeMonoid

variable {A S : Type*} [Semigroup S]

namespace TestCode
variable {s : PosWord A →ₙ* S} {C : Tests S} (c : TestCode s C)

noncomputable def deletedCFG (n : ℕ) : GeneralCFG (Bounded n) A :=
  general c.a c.b c.xi n (.required n)

theorem deletedCFG_positive (n : ℕ) : FanOne.PositiveRules (c.deletedCFG n) := by
  classical
  intro r hr
  obtain ⟨b,hB,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hB
  have hWidth := c.depthCfg_width
  change (rule c.a c.b c.xi k).pre.toList.map Sum.inl++_++_≠[]
  intro h
  have h₀ := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
  have h₁ : (rule c.a c.b c.xi k).pre.length=0 :=
    List.length_eq_zero_iff.mpr (List.map_eq_nil_iff.mp h₀)
  cases k <;> simp only [rule,code_length c.length_eq] at h₁ <;> omega

noncomputable def deletedRaw (n : ℕ) : CountedMCFG A (Bounded n) where
  grammar := FanOne.grammar (c.deletedCFG n)
  start := cap n (.required n)
  rootFan := rfl
  ruleTable := FanOne.ruleTable (c.deletedCFG n) (c.deletedCFG_positive n)
  exactRules := FanOne.ruleTable_exact (c.deletedCFG n) (c.deletedCFG_positive n)

theorem deletedRaw_lang (n : ℕ) : (c.deletedRaw n).lang=c.diagonalDeletion n := by
  change {w | ∃ p : Tree (FanOne.grammar (c.deletedCFG n)) (cap n (.required n)),
    FanOne.treeWord _ p=w}=_
  rw [FanOne.lang_eq _ (by rfl) (c.deletedCFG_positive n)]
  exact c.diagonalDeletion_cfg n

noncomputable def deletedNative (n : ℕ) (hn : 0<n) :
    CountedMCFG A (Successful.Retained (c.deletedRaw n)) :=
  Successful.trim (c.deletedRaw n) ((c.deletedRaw_lang n).symm ▸ c.diagonalDeletion_nonempty hn)

theorem deletedNative_lang (n : ℕ) (hn : 0<n) :
    (c.deletedNative n hn).lang=c.diagonalDeletion n :=
  (Successful.trim_lang (c.deletedRaw n) _).trans (c.deletedRaw_lang n)

theorem deletedNative_admitted (n : ℕ) (hn : 0<n) :
    ∃ τ, Admitted s (c.deletedNative n hn) τ 1 1 ∧ (c.deletedNative n hn).RuleRankLE 2 := by
  obtain ⟨τ,hPos,hT⟩ := Successful.trim_thick_exists (c.deletedRaw n)
    ((c.deletedRaw_lang n).symm ▸ c.diagonalDeletion_nonempty hn)
  refine ⟨τ,⟨?_,fun _ => le_rfl,?_,hPos,hT,?_⟩,?_⟩
  · exact Successful.good (c.deletedRaw n) (FanOne.good _)
  · exact Successful.trim_each_label (c.deletedRaw n) _
  · exact (subUpTo_one_iff s _).mpr ((c.deletedNative_lang n hn).symm ▸ c.diagonalDeletion_sub n)
  · exact Successful.trim_rank (c.deletedRaw n) _
      (FanOne.grammar_rank _ (c.diagonalDeletion_cfg_rank n))

theorem unpadded_admitted (n : ℕ) :
    Admitted s (c.unpadded.counted n) (c.unpadded.thickness n) 1 1 ∧
      (c.unpadded.counted n).RuleRankLE 2 := by
  have hT := c.unpadded.counted_thickness n
  have hPos : 0<c.unpadded.thickness n := by
    obtain ⟨r,hr⟩ := c.unpadded.counted_each_label n (c.unpadded.counted n).start
    obtain ⟨p,_,hLen⟩ := hT _ r hr
    exact p.weight_positive.trans_le hLen
  exact ⟨⟨c.unpadded.counted_good n,fun X => (c.unpadded.counted_fan n X).le,
    c.unpadded.counted_each_label n,hPos,hT,(subUpTo_one_iff s _).mpr
      ((c.unpadded_counted_lang n).symm ▸ c.unpadded_sub n)⟩,c.unpadded.counted_rank n⟩

end TestCode

/-- The four evidence obstructions use literally the same word.
For each operator or text learner, the success assumption is only
on the smaller rank-two fan-out-one class. -/
def RankTwoPresentation (s : PosWord A →ₙ* S) (L : Set (Word A)) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (G : CountedMCFG A N) (τ : ℕ),
    Admitted s G τ 1 1 ∧ G.RuleRankLE 2 ∧ G.lang=L

theorem diagonal_required_word [Finite S] [Encodable (Word A)]
    (K : MinimalIdeal S) (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (bad : ¬FibreCondition K s) :
    ∃ (e : S) (b : ℕ), ∀ n>0,
      ∃ (G : CountedMCFG A (Unit⊕Fin (n+1))) (τ : ℕ) (w : Word A),
        Admitted s G τ 1 1 ∧ G.RuleRankLE 2 ∧ G.g+τ+1≤b*n ∧
        w∈G.lang ∧ extendTyping s w=(e : WithOne S) ∧ 2^n≤w.length ∧
        (∀ (v : PosWord A), s v=e → WordDist G.lang v.val w → v.val=w) ∧
        (∀ {H : Type} (op : Set (Word A)→H) (lang : H→Set (Word A)),
          (∀ L, RankTwoPresentation s L → ∃ Q, CharSample op lang L Q) →
          ∀ P, CharSample op lang G.lang P → w∈P) ∧
        (∀ {H : Type} (op : List (Word A)→H) (lang : H→Set (Word A)),
          (∀ L, RankTwoPresentation s L → TxtExOn op lang L) →
          ∀ P, SemanticLock op lang G.lang P → w∈P) ∧
        (∀ P : Set (Word A), P⊆G.lang →
          (∀ L, SubOne L s → P⊆L → G.lang⊆L) → w∈P) := by
  classical
  obtain ⟨c⟩ := diagonal_hard_code K s onto bad
  obtain ⟨b,hB⟩ := c.unpadded_rule_bound
  refine ⟨c.e,b,?_⟩
  intro n hn
  let G := c.unpadded.counted n
  let τ := c.unpadded.thickness n
  let w := c.unpadded.exceptional n
  have hGa : G.lang=c.unpadded.target n := c.unpadded_counted_lang n
  have hApp := c.unpadded_admitted n
  have hW := c.unpadded_mem n
  have hSmall : RankTwoPresentation s (c.diagonalDeletion n) := by
    obtain ⟨dτ,hAd,hRank⟩ := c.deletedNative_admitted n hn
    exact ⟨_,inferInstance,c.deletedNative n hn,dτ,hAd,hRank,c.deletedNative_lang n hn⟩
  refine ⟨G,τ,w,hApp.1,hApp.2,hB n hn,hGa.symm ▸ hW,
    (c.unpadded_pass_iff hW).mpr rfl,c.unpadded_length n,?_,?_,?_,?_⟩
  · intro v hV hD
    exact c.forced_representative n v hV (hGa ▸ hD)
  · intro H op lang hOp P hP
    obtain ⟨Q,hQ⟩ := hOp _ hSmall
    exact c.forced_sample n (hGa ▸ hP) hQ
  · intro H op lang hOp P hP
    exact c.forced_lock hn (hGa ▸ hP) (hOp _ hSmall)
  · intro P hP hQ
    exact c.forced_inclusion n (hGa ▸ hP) (hGa ▸ hQ)

end P13.Lower
