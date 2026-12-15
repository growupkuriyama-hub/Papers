import P13.RegularTestGraph

open P13.RegularTestGraph

private def edges (p : Bool) (a : Fin 3) : Bool :=
  if a = 2 then false else p

-- Two distinct labels give parallel internal edges; label 2 resets to false.
example : hasInternalBranch (pairStep edges) (true, false) := by
  exact ⟨(true, false), 0, 1, by decide, ⟨[], rfl⟩, ⟨[], rfl⟩, ⟨[], rfl⟩⟩

example : ∃ w, stays edges false w ∧ run edges true w = run edges false w := by
  apply (reset_iff_restricted_diagonal edges (by decide : true ≠ false)).1
  exact ⟨[2], by decide, rfl, rfl⟩

-- Unrestricted merging is not enough: the second coordinate cannot return.
private theorem constant_run_false (w : List Unit) :
    run (fun _ _ => false : Bool → Unit → Bool) false w = false := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

example : (∃ w : List Unit,
      run (fun _ _ => false) false w = run (fun _ _ => false) true w) ∧
    ¬ ∃ w : List Unit, stays (fun _ _ => false) true w ∧
      run (fun _ _ => false) false w = run (fun _ _ => false) true w := by
  constructor
  · exact ⟨[()], rfl⟩
  · intro hw
    obtain ⟨z, _, h, _⟩ :=
      (reset_iff_restricted_diagonal (fun _ _ => false) (by decide : false ≠ true)).2 hw
    rw [constant_run_false] at h
    contradiction

#print axioms P13.RegularTestGraph.reset_iff_restricted_diagonal
#print axioms P13.RegularTestGraph.equal_length_returns_iff_internal_branch
#print axioms P13.RegularTestGraph.graph_marks_iff_dfa_witness
