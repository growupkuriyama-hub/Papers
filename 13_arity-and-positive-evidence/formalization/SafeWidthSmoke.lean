import P13.WidthReplay
import P13.OrderedRamsey

open P13.OneHole P13.Observation

private def colour (i j : ℕ) : Bool := decide ((i+j)%2=0)

-- A two-colour instance with genuine variation, not a constant graph.
example : colour 0 1 ≠ colour 0 2 := by decide

example : ∃ c : Bool, ∃ xs : List ℕ, xs.length=3 ∧ xs.Sublist (List.range 127) ∧
    xs.Pairwise (fun i j => colour i j=c) :=
  ordered_homogeneous colour (List.range 127) 3 (by rw [List.length_range]; decide)

#check @factorial_idempotent
#check @shortening_from_safe_chain
