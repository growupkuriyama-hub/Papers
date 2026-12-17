import P11.RetainedWordSize

/-! Qualitative positive implication of Theorem B for the four finite
binary rule forms. The costs are measured against the original rule
table, not against the refined grammar. Locking uses the exact learner
with a correct Boolean membership adapter (no runtime claim). -/

namespace P11.FixedTyping.NullableBinaryCFG
open DirectWordRec

variable {N A : Type*} {G : NullableBinaryCFG N A}

theorem hasShort_retained {T : ℕ} (h : G.HasShort T) : G.retained.HasShort T := by
  intro X p
  obtain ⟨q, hq⟩ := h p.forgetRetained
  exact ⟨q.retain X.property.2, by simpa using hq⟩

theorem retained_table_counts [Fintype N] [Fintype A]
    (R : RuleTable N A) [Fintype R.raw.Retained] :
    Fintype.card R.raw.Retained ≤ R.presentationSize ∧
      Fintype.card R.raw.retained.Production ≤ R.presentationSize := by
  have hr : Fintype.card R.raw.retained.Production ≤ Fintype.card R.raw.Production :=
    Fintype.card_le_of_injective _ Production.forgetPruning_injective
  have hsize := hr.trans R.rule_count
  exact ⟨(label_count_of_productive R.raw.retained_productive).trans hsize, hsize⟩

def evidencePolynomial (m c d n : ℕ) : ℕ :=
  (n*m + n*m^2 + 1)*((n*m + 1)*(1+c*n^d))

open FreeMonoid
variable {S : Type*} [Semigroup S] [Fintype S]

local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

theorem polynomial_word_evidence [Fintype A] [DecidableEq (FreeMonoid A)]
    [DecidableEq S] [Nonempty S] (K : MinimalIdeal S)
    (t : PosWord A →ₙ* S) (onto : Function.Surjective t) (hF : FibreCondition K t) :
    ∃ c d : ℕ, ∀ {N : Type*} [Fintype N] (R : RuleTable N A)
      (_hL : R.raw.lang.Nonempty) (_hS : PositiveWordSubst R.raw.lang t) T,
      R.raw.HasShort T →
      ∀ (accept : Finset (FreeMonoid A) → FreeMonoid A → Bool)
        (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar (extendTyping t)
          (D : Set (FreeMonoid A))).lang),
      ∃ C σ, Characteristic (extendTyping t) R.raw.lang C ∧
        SemanticLock (wordMachine (extendTyping t) accept haccept).hyp
          (wordMachine (extendTyping t) accept haccept).lang R.raw.lang σ ∧
        (∑ w ∈ C, datumCost w) ≤
          evidencePolynomial (Fintype.card (WithOne S)) c d (R.presentationSize+T+2) ∧
        (σ.map datumCost).sum ≤
          evidencePolynomial (Fintype.card (WithOne S)) c d (R.presentationSize+T+2) := by
  classical
  obtain ⟨c, d, bound⟩ := polynomial_repThickness K t onto hF
  refine ⟨c, d, ?_⟩
  intro N _ R hL hS T hT accept haccept
  letI : Fintype R.raw.Retained := Fintype.ofFinite _
  let G := R.raw.retained
  let s := extendTyping t
  have heq : G.lang = R.raw.lang := R.raw.retained_lang
  have hLG : G.lang.Nonempty := heq.symm ▸ hL
  have hSG : PositiveWordSubst G.lang t := heq.symm ▸ hS
  have hW : WordSubst G.lang s := wordSubst_extendTyping hSG
  have hc0 := retained_table_counts R
  have hR := bound G hSG T (hasShort_retained hT)
  obtain ⟨C, σ, hC, hσ, hc, hlock⟩ := wordMachine_evidence G hLG hW haccept
  rw [heq] at hC hσ
  let m := Fintype.card (WithOne S)
  let n := R.presentationSize+T+2
  have hn : R.presentationSize ≤ n := by dsimp [n]; omega
  have hbn : Fintype.card R.raw.Retained + T + 2 ≤ n := by dsimp [n]; omega
  have hlabels : Fintype.card (G.TypedRetained s) ≤ n*m :=
    (refinement_label_count (G := G) (s := s)).trans
      (Nat.mul_le_mul_right _ (hc0.1.trans hn))
  have hprods : Fintype.card (G.refinement s).Production ≤ n*m^2 :=
    (refinement_rule_count (G := G) (s := s)).trans
      (Nat.mul_le_mul_right _ (hc0.2.trans hn))
  have hinit : (initialSet (G.refinement s)).card ≤ n*m :=
    (Finset.card_le_univ _).trans hlabels
  have hrep : max 1 (repThickness hW) ≤ 1+c*n^d :=
    max_le (Nat.le_add_right _ _)
      ((hR.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbn d))).trans (Nat.le_add_left _ _))
  have hwide : (Fintype.card (G.TypedRetained s)+1)*max 1 (repThickness hW)
      ≤ (n*m+1)*(1+c*n^d) :=
    Nat.mul_le_mul (Nat.add_le_add_right hlabels _) hrep
  exact ⟨C, σ, hC, hσ,
    hc.trans (Nat.mul_le_mul ((Nat.add_le_add hinit hprods).trans (Nat.le_succ _)) hwide),
    hlock.trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hinit hprods) _) hwide)⟩

end P11.FixedTyping.NullableBinaryCFG
