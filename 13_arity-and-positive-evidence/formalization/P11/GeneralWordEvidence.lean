import P11.GeneralCFG
import P11.PolynomialWordEvidence

/-! The binary-form bound now applies to arbitrary literal right-hand
sides, including grammars with nullable rules, useless labels and
unit cycles. The learner still uses the same Boolean membership
interface; no runtime claim is made. -/

namespace P11.FixedTyping.GeneralCFG

open FreeMonoid DirectWordRec NullableBinaryCFG

variable {N A S : Type*} [Fintype A] [Semigroup S] [Fintype S]

local instance : Fintype (WithOne S) := inferInstanceAs (Fintype (Option S))

private theorem evidencePolynomial_mono (m c d : ℕ) :
    Monotone (evidencePolynomial m c d) := by
  intro x y h
  unfold evidencePolynomial
  gcongr

/-- The original size and thickness provide a quadratic budget for
the binary grammar. The combined evidence bound is still polynomial
in those original quantities. -/
theorem polynomial_general_word_evidence [DecidableEq (FreeMonoid A)]
    [DecidableEq S] [Nonempty S] (K : MinimalIdeal S)
    (t : PosWord A →ₙ* S) (onto : Function.Surjective t) (hF : FibreCondition K t) :
    ∃ c d : ℕ, ∀ {N : Type*} [Fintype N] (G : GeneralCFG N A)
      (_hL : G.lang.Nonempty) (_hS : PositiveWordSubst G.lang t) T,
      G.HasShort T →
      ∀ (accept : Finset (FreeMonoid A) → FreeMonoid A → Bool)
        (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar (extendTyping t)
          (D : Set (FreeMonoid A))).lang),
      ∃ C σ, Characteristic (extendTyping t) G.lang C ∧
        SemanticLock (wordMachine (extendTyping t) accept haccept).hyp
          (wordMachine (extendTyping t) accept haccept).lang G.lang σ ∧
        (∑ w ∈ C, datumCost w) ≤ evidencePolynomial (Fintype.card (WithOne S)) c d
          (10 * (G.presentationSize + T + 2)^2) ∧
        (σ.map datumCost).sum ≤ evidencePolynomial (Fintype.card (WithOne S)) c d
          (10 * (G.presentationSize + T + 2)^2) := by
  classical
  obtain ⟨c, d, hbin⟩ := polynomial_word_evidence K t onto hF
  refine ⟨c, d, ?_⟩
  intro N _ G hL hS T hT accept haccept
  letI : Fintype G.Label := inferInstance
  let Q := G.presentationSize * max 1 T
  obtain ⟨C, σ, hc, hs, hcc, hsc⟩ := hbin G.binaryTable
    (G.binary_lang.symm ▸ hL) (G.binary_lang.symm ▸ hS) Q
    (G.binary_hasShort hL hT) accept haccept
  rw [G.binary_lang] at hc hs
  let m := G.presentationSize + T + 2
  have hsm : G.presentationSize ≤ m := by dsimp [m]; omega
  have htm : max 1 T ≤ m := by dsimp [m]; omega
  have hn : m ≤ m^2 := by
    rw [pow_two]
    have h1 : 1 ≤ m := by dsimp [m]; omega
    simpa using Nat.mul_le_mul_left m h1
  have hl : 2 ≤ m^2 := (show 2 ≤ m by dsimp [m]; omega).trans hn
  have hq : Q ≤ m^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hsm htm
  have hb := G.binary_size_bound.trans (Nat.mul_le_mul_left 8 (hsm.trans hn))
  have hm : G.binaryTable.presentationSize + Q + 2 ≤ 10*m^2 := by omega
  exact ⟨C, σ, hc, hs, hcc.trans (evidencePolynomial_mono _ _ _ hm),
    hsc.trans (evidencePolynomial_mono _ _ _ hm)⟩

end P11.FixedTyping.GeneralCFG
