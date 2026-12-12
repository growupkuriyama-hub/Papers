import P13.PeriodicPrefix

open P13

private def period : List ℕ := [0,1]

example : PeriodicPrefix period [0,1,0] (by decide) := by
  intro i hi
  have h : i=0 ∨ i=1 ∨ i=2 := by simp at hi; omega
  rcases h with rfl | rfl | rfl <;> rfl

example : ¬ PeriodicPrefix period [0,0] (by decide) := by
  intro h
  have he := h 1 (by decide)
  exact (by decide : (0 : ℕ) ≠ 1) he

example (x : Word (Fin 2)) :
    ∃ y, Reduction (∅ : Set (LoopCut (Fin 2))) x y ∧
      ∀ z, ¬Decreasing (∅ : Set (LoopCut (Fin 2))) y z :=
  exists_irreducible ∅ x
