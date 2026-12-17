import P11.CommutativeFibreClassification

open FreeMonoid P11.FixedTyping
open LowerSourceParser LowerCodeWords LowerEncodedMarkers LowerWitnessGrammar

private def a : FreeMonoid (Fin 2) := ofList [0,0,1]
private def b : FreeMonoid (Fin 2) := ofList [0,1,0]
private def xi : FreeMonoid (Fin 2) := ofList [1]

example : encode a b xi (fullWord 2) ∈ (general a b xi 2 (.all 2)).binary.lang := by
  rw [GeneralCFG.binary_lang, general_lang _ _ _ _ _ (by decide)]
  exact (word_complete a b xi (fullWord_mem 2) le_rfl).1

example : encode a b xi (reducedWord 2) ∈ (general a b xi 2 (.required 2)).binary.lang := by
  rw [GeneralCFG.binary_lang, general_lang _ _ _ _ _ (by decide)]
  exact (word_complete a b xi (reducedWord_mem 2) le_rfl).2
    (reducedWord_has_reduced (by decide))

example : (general a b xi 2 (.all 2)).binaryTable.presentationSize ≤
    8 * ((1+5*2)*(2*width a xi+3)) :=
  ((general a b xi 2 (.all 2)).binary_size_bound.trans
    (Nat.mul_le_mul_left _ (general_size a b xi 2 (.all 2)))).trans
      (Nat.mul_le_mul_left _ (presentation_bound (by decide) 2))

example {S : Type*} [Semigroup S] [Fintype S] [DecidableEq S] [Nonempty S]
    (K : MinimalIdeal S) (t : PosWord (Fin 2) →ₙ* S) (onto : Function.Surjective t) :
    FibreCondition K t ↔ PolynomialGeneralEvidence t :=
  (commutative_fibre_classification K t onto).2
