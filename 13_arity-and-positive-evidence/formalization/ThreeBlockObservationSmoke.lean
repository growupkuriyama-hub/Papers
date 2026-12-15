import P13.ThreeBlockObservation

open P11.FixedTyping P13.Observation P13.ThreeBlockDFA

-- Replay the independence theorem against the paper's existing notions.
example {A S T : Type} [Semigroup S] [Semigroup T] [Fintype S] [Fintype T]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (hs : Function.Surjective s) (ht : Function.Surjective t)
    (C : Set S) (D : Set T)
    (sameTest : ∀ w, TestLanguage s C w ↔ TestLanguage t D w) :
    RestrictedFibreCondition {C} s ↔ RestrictedFibreCondition {D} t :=
  test_fibre_independent_of_morphism s t hs ht C D sameTest

#print axioms P13.ThreeBlockDFA.test_fibre_failure_iff_blockWitness
#print axioms P13.ThreeBlockDFA.test_fibre_independent_of_morphism
#print axioms P13.ThreeBlockDFA.family_failure_iff_some_blockWitness
