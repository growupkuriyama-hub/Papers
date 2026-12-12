import P11.LocalPeriodPositiveRepresentative

open P11.FixedTyping
open P11.FixedTyping.LocalPeriod

example : ∃ j, 0<j ∧ j≤3 ∧ WordDist (Set.univ : Set (FreeMonoid Nat))
    ((FreeMonoid.of 1)^6) ((FreeMonoid.of 1)^j) := by
  apply residue_positive (by decide) (by decide)
  intro _ _
  exact iff_of_true trivial trivial

example : (6-1 : ℕ)%3+1=3 ∧ (7-1 : ℕ)%3+1=1 := by decide
