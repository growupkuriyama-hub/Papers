import P13.ThreeBlockDFA

open P13.ThreeBlockDFA

private def step (q : Bool) (a : Fin 3) : Bool :=
  if a = 2 then false else q

example :
    ∃ U V Z : List (Fin 3), U = repeatWord [0] 1 ∧ V = repeatWord [1] 1 ∧
      Z = repeatWord [2] 1 ∧ 0 < U.length ∧ U.length = V.length ∧
      U.length = Z.length ∧ U ≠ V ∧ U ≠ Z ∧ V ≠ Z ∧
      ∀ w, product U V Z w →
        (run step true ([] ++ w ++ []) = true ↔ cleanProduct U V Z w) := by
  simpa using dfa_to_three_blocks step id true true false [] [] [0] [1] [2]
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : run step true (encode [0] [1] [2] [.left, .right, .left]) = true := by decide
example : run step true (encode [0] [1] [2] [.left, .reset, .right]) = false := by decide

#print axioms P13.ThreeBlockDFA.dfa_to_three_blocks
#print axioms P13.ThreeBlockDFA.exposed_to_three_blocks
