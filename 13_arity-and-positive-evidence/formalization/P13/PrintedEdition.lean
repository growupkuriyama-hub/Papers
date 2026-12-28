import P13.PrintedWitness

/-! The operator of Theorem 2.7(a), Proposition 3.9 and Corollary 3.11, stated for the printed
grammars of Definition 3.1. -/
namespace P13.Printed

open Finset P11.FixedTyping P13.General P13.Observation P13.MainEvidence
open P13.TupleContext hiding fill
open P13.MCFG.TupleLearning.NativeLearner P13.NativeUnrestrictedOperator P11.FixedTyping.DirectWordRec

variable {A S : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]

local instance : DecidableEq (Word A) := wordListDecEq

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem uncapped_iff {f : ℕ} (hf : 0 < f) (s : PosWord A →ₙ* S) (K : Finset (Word A)) (w : Word A) :
    w ∈ words (lang (MRecAll s (dataSet K) f)) ↔
      (∃ R, PrintedPositive hf s K R w) ∨ (w = 1 ∧ (1 : Word A) ∈ K) := by
  have : w ∈ words (lang (MRecAll s (dataSet K) f)) ↔
      ∃ c, w ∈ words (lang (MRecCap s (dataSet K) f c)) := by
    change w.toList ∈ lang (MRecAll s (dataSet K) f) ↔ _
    rw [uncapped_language, Set.mem_iUnion]; rfl
  rw [this]
  constructor
  · rintro ⟨c, h⟩
    exact ((capped_iff hf c K w).mp h).imp (fun h => ⟨c, h⟩) id
  · rintro (⟨R, h⟩ | h)
    · exact ⟨R, (capped_iff hf R K w).mpr (Or.inl h)⟩
    · exact ⟨0, (capped_iff hf 0 K w).mpr (Or.inr h)⟩

/-- The enlarged data K ∪ nf_s⁻¹(K) of Proposition 3.9, as a finite set. -/
def enlarged (s : PosWord A →ₙ* S) (alphabet : List A) (K : Finset (Word A)) : Finset (Word A) :=
  NativeUnrestrictedData.data s alphabet K

theorem mem_enlarged (s : PosWord A →ₙ* S) {alphabet : List A} (all : ∀ a, a ∈ alphabet)
    (K : Finset (Word A)) (w : Word A) :
    w ∈ enlarged s alphabet K ↔ w ∈ K ∨ Collect.normalize s w ∈ K :=
  NativeUnrestrictedData.data_exact s alphabet all K w

/-- The computable operator of Theorem 2.7(a) has the languages of the printed grammars:
Rec_s(K) if f = 1, and MRec_{f,s}(K ∪ nf_s⁻¹(K)) if f ≥ 2. -/
theorem mainOperator_printed (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0 < f) (alphabet : List A)
    (K : Finset (Word A)) :
    (mainOperator s hf alphabet).lang ((mainOperator s hf alphabet).build K) =
      if f = 1 then words (lang (Rec s (dataSet K)))
      else words (lang (MRecAll s (dataSet (enlarged s alphabet K)) f)) := by
  by_cases h1 : f = 1
  · subst h1
    simp only [mainOperator, if_true]
    exact (rec_language s K).symm
  · have e : mainOperator s hf alphabet = ⟨OrdinaryCode A f, uncappedCode hf s alphabet,
        codeLanguage, uncappedAccepts hf s alphabet, uncappedAccepts_exact hf s alphabet⟩ := if_neg h1
    rw [e, if_neg h1]
    change codeLanguage (uncappedCode hf s alphabet K) = _
    rw [uncapped_language_printed]
    ext w
    exact (uncapped_iff hf s (enlarged s alphabet K) w).symm

/-- A characteristic sample for an operator that is given by its languages. -/
abbrev Char (Op : Finset (Word A) → Set (Word A)) (L : Set (Word A)) (F : Finset (Word A)) : Prop :=
  OperatorTexts.Characteristic Op id L F

/-- Corollary 3.11 for the printed operators, first part: O(|G|) words and polynomial cost. For Rec_s
the CFGs may have any rank, for MRec^{≤c} the rank is at most c. -/
theorem update_samples (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h c : ℕ} (hf : 0 < f) (hfh : f ≤ h)
    (ok : 2 ≤ h ∨ FibreCondition I s) (hc : 1 ≤ c) :
    (∃ c₀ c₁ d : ℕ, ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s 1 h G P t → ∃ F : Finset (Word A),
        Char (fun K => words (lang (Rec s (dataSet K)))) (words (lang G)) F ∧
        F.card ≤ c₀ * size P ∧ cost F ≤ c₁*(size P + t + 1)^d) ∧
    (∃ c₀ c₁ d : ℕ, ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s f h G P t → (∀ X ρ, (X, ρ) ∈ G.rules → ρ.rank ≤ c) → ∃ F : Finset (Word A),
        Char (fun K => words (lang (MRecCap s (dataSet K) f c))) (words (lang G)) F ∧
        F.card ≤ c₀ * size P ∧ cost F ≤ c₁*(size P + t + 1)^d) := by
  constructor
  · obtain ⟨c, d, hS⟩ := word_samples s onto (h := h) (by omega)
      (ok.imp_right (all_tests_iff_paper11 I s).mpr)
    refine ⟨c, c, d, fun G P t hP => ?_⟩
    obtain ⟨F, f1, f2, f3⟩ := hS G P t hP
    refine ⟨F, ⟨f1.1, fun K a b => ?_⟩, f2, f3⟩
    exact (rec_language s K).trans (f1.2 K a b)
  · obtain ⟨c₀, c₁, d, hS⟩ := fixed_rank_upper I s onto hf hfh ok hc
    refine ⟨c₀, c₁, d, fun G P t hP hr => ?_⟩
    obtain ⟨F, f1, f2, f3⟩ := hS G P t hP hr
    refine ⟨F, ⟨f1.1, fun K a b => ?_⟩, f2, f3⟩
    exact (capped_language s hf hc K).trans (f1.2 K a b)

/-- Proposition 3.9 for the printed operator K ↦ MRec_{f,s}(K ∪ nf_s⁻¹(K)). -/
theorem reduced_printed (s : PosWord A →ₙ* S) {f h : ℕ} (hf : 0 < f) (hfh : f ≤ h) (h2 : 2 ≤ h)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) :
    (∀ (K : Finset (Word A)) (L : Set (List A)), L ∈ Promise s h → (K : Set (Word A)) ⊆ words L →
      (K : Set (Word A)) ⊆ words (lang (MRecAll s (dataSet (enlarged s alphabet K)) f)) ∧
      words (lang (MRecAll s (dataSet (enlarged s alphabet K)) f)) ⊆ words L) ∧
    ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : Grammar A N) (P : Finset (N × Rule A N)) (t : ℕ),
      Presents s f h G P t → ∃ F : Finset (Word A),
        Char (fun K => words (lang (MRecAll s (dataSet (enlarged s alphabet K)) f)))
          (words (lang G)) F ∧
        (∀ w ∈ F, Collect.OnePowerShape (blockLength A S) (Fintype.card A^blockLength A S) w) ∧
        cost F ≤ c*(size P + t + 1)^d := by
  have e : ∀ K : Finset (Word A), words (lang (MRecAll s (dataSet (enlarged s alphabet K)) f)) =
      codeLanguage (uncappedCode hf s alphabet K) := by
    intro K
    rw [uncapped_language_printed]
    ext w
    exact uncapped_iff hf s (enlarged s alphabet K) w
  constructor
  · intro K L hL hK
    rw [e]
    exact uncappedCode_valid hf s alphabet all hfh h2 K _ (promise_iff.mp hL) hK
  · obtain ⟨c, d, hS⟩ := reduced_samples s hf hfh h2 alphabet all
    refine ⟨c, d, fun G P t hP => ?_⟩
    obtain ⟨F, f1, f2, f3⟩ := hS G P t hP
    exact ⟨F, ⟨f1.1, fun K a b => (e K).trans (f1.2 K a b)⟩, f2, f3⟩

end P13.Printed
