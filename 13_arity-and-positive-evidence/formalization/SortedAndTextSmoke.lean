import P13.SortedSelectedTests

open P13.OperatorTexts

def toyOp (D : Finset ℕ) : Finset ℕ := D
def toyLang (D : Finset ℕ) : Set ℕ := ↑D
def toyAccept (D : Finset ℕ) (w : ℕ) : Bool := decide (w∈D)
theorem toyCorrect : ∀ D w, toyAccept D w=true ↔ w∈toyLang (toyOp D) := by
  intro D w
  exact decide_eq_true_iff

-- The repeated smallest datum forces a rebuild on the whole prefix.
example : hypothesis toyOp toyLang toyAccept toyCorrect [2,3,2] = {2,3} := by decide
example : ((machine toyOp toyLang toyAccept toyCorrect).run [2,3,2]).repeated=true := by decide
example : ([2,3,2].map (fun n : ℕ => n+1)).sum = 10 := by decide

#check @P13.SortedLearning.Grammar.selected_characteristic
#check @P13.SortedLearning.Grammar.witness_length_cost
#check @P13.OperatorTexts.forces_inclusion
#check @P13.OperatorTexts.identifies
#check @P13.OperatorTexts.cheapest_repeat
