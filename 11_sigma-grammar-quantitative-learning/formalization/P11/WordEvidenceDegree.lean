import P11.GeneralPositiveThickness
import Mathlib.Tactic.Ring

/-! The sample cardinality, maximum word length and extra lock datum
are charged separately. In particular polynomial growth in the
representative length does not need to be compounded with the
quadratic budget used to obtain a positive grammar. -/

namespace P11.FixedTyping.NullableBinaryCFG

open FreeMonoid DirectWordRec
variable {N A M : Type*} [Fintype N] [Fintype A] [Monoid M] [Fintype M]

/-- If representative thickness is already bounded by degree d in a
budget b and the binary presentation size is linear in b, the word
learner's two evidence costs have degree at most d+2. No computation
of representatives or membership routine is assumed here. -/
theorem wordEvidence_degree_add_two [DecidableEq (FreeMonoid A)]
    (R : RuleTable N A) (s : FreeMonoid A →* M)
    (hL : R.raw.lang.Nonempty) (hS : WordSubst R.raw.lang s)
    {b d c k : ℕ} (hb : 1 ≤ b) (hsize : R.presentationSize ≤ k*b)
    (hr : repThickness hS ≤ c*b^d)
    (accept : Finset (FreeMonoid A) → FreeMonoid A → Bool)
    (haccept : ∀ D w, accept D w = true ↔ w ∈ (grammar s (D : Set (FreeMonoid A))).lang) :
    let K := k * Fintype.card M ^ 2
    ∃ F σ, Characteristic s R.raw.lang F ∧
      SemanticLock (wordMachine s accept haccept).hyp (wordMachine s accept haccept).lang
        R.raw.lang σ ∧
      (∑ w ∈ F, datumCost w) ≤ ((2*K+1)*(K+1)*(c+1))*b^(d+2) ∧
      (σ.map datumCost).sum ≤ ((2*K+1)*(K+1)*(c+1))*b^(d+2) := by
  classical
  dsimp only
  let G := R.raw
  let K := k * Fintype.card M ^ 2
  have hR : Fintype.card (G.refinement s).Production ≤ K*b := by
    calc
      _ ≤ Fintype.card G.Production * Fintype.card M ^ 2 :=
        refinement_rule_count
      _ ≤ R.presentationSize * Fintype.card M ^ 2 := Nat.mul_le_mul_right _ R.rule_count
      _ ≤ (k*b) * Fintype.card M ^ 2 := Nat.mul_le_mul_right _ hsize
      _ = _ := by dsimp [K]; ring
  have hN : Fintype.card (G.TypedRetained s) ≤ K*b :=
    (label_count_of_productive (G.typed s).retained_productive).trans hR
  have hI : (initialSet (G.refinement s)).card ≤ K*b :=
    (Finset.card_le_univ _).trans hN
  have ha : (initialSet (G.refinement s)).card + Fintype.card (G.refinement s).Production + 1
      ≤ (2*K+1)*b := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.two_mul]; omega
  have ha' : (initialSet (G.refinement s)).card + Fintype.card (G.refinement s).Production
      ≤ (2*K+1)*b := by omega
  have hn : Fintype.card (G.TypedRetained s) + 1 ≤ (K+1)*b := by
    rw [Nat.add_mul,Nat.one_mul]; omega
  have hone : 1 ≤ b^d := by simpa using Nat.pow_le_pow_left hb d
  have hrep : max 1 (repThickness hS) ≤ (c+1)*b^d := by
    rw [Nat.add_mul,Nat.one_mul]
    exact max_le (hone.trans (Nat.le_add_left _ _)) (hr.trans (Nat.le_add_right _ _))
  obtain ⟨F,σ,hF,hσ,hFcost,hσcost⟩ := wordMachine_evidence G hL hS haccept
  have heq : ((2*K+1)*b)*(((K+1)*b)*((c+1)*b^d)) =
      ((2*K+1)*(K+1)*(c+1))*b^(d+2) := by
    rw [pow_add,pow_two]
    ring
  refine ⟨F,σ,hF,hσ,?_,?_⟩
  · exact hFcost.trans ((Nat.mul_le_mul ha' (Nat.mul_le_mul hn hrep)).trans_eq heq)
  · exact hσcost.trans ((Nat.mul_le_mul ha (Nat.mul_le_mul hn hrep)).trans_eq heq)

end P11.FixedTyping.NullableBinaryCFG
