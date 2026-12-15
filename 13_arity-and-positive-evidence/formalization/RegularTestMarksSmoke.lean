import P13.RegularTestMarks

open P13.RegularTestGraph Relation
private def d (_ : Bool) (_ : Unit) := false

example : ReflTransGen (restrictedArc d) (true, false) (false, false) :=
  ReflTransGen.single ⟨⟨(), rfl⟩, ⟨reaches_refl d false, reaches_refl d false⟩⟩

example : ¬ restrictedArc d (false, true) (false, false) := by
  intro h
  obtain ⟨w, hw⟩ := h.2.2
  have alwaysFalse (u : List Unit) : run d false u = false := by
    induction u with
    | nil => rfl
    | cons a u ih => exact ih
  have hfalse := alwaysFalse w
  exact Bool.noConfusion (hfalse.symm.trans hw)

#print axioms P13.RegularTestGraph.restricted_path_iff
#print axioms P13.RegularTestGraph.reverse_search_exact
#print axioms P13.RegularTestGraph.marks_exact
