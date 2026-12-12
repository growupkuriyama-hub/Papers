import P13.PrefixFuel

open P13 P13.Search P11.FixedTyping

example : prefixFuel (Fin 1) (Fin 1) 2 = 16^10 * 3^10 := by native_decide

-- No letters: the set of prefix-and-letter states is empty.
example : prefixFuel (Fin 0) (Fin 1) 2 = 0 := by native_decide

example {A S : Type*} [Fintype A] [LinearOrder A] [Semigroup S]
    [Fintype S] [DecidableEq S] (s : PosWord A →ₙ* S) (n : ℕ) :
    (entryStates s n).ncard ≤ prefixFuel A S n :=
  (entryStates_card s n).2
