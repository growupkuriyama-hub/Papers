import P11.TreeChart

open P11 P11.GroundTrees

private def ty (_ : Unit) (_ : Tree) : Unit := ()

private def op (f m : Nat) : TypedOp (fun _ : Unit => Tree) (fun _ => Unit) ty where
  arity := m
  arg := fun _ => ()
  out := ()
  eval := fun ts => .node f (List.ofFn ts)
  evalType := fun _ => ()
  preserves := fun _ => rfl

private def leafRule : Rule ty (fun _ => Bool) :=
  ⟨op 0 0, false, fun _ => false⟩

private def binaryRule : Rule ty (fun _ => Bool) :=
  ⟨op 1 2, true, fun _ => false⟩

private def G : Grammar ty (fun _ => Bool) () :=
  ⟨{r | r = leafRule ∨ r = binaryRule}, {true}⟩

private def presentation : G.FinitePresentation where
  sorts := [()]
  allSorts := by intro i; cases i; simp
  nts := fun _ => [false, true]
  allNts := by intro _ x; cases x <;> simp
  rules := [⟨leafRule, Or.inl rfl⟩, ⟨binaryRule, Or.inr rfl⟩]
  allRules := by
    rintro ⟨r, hr⟩
    rcases hr with rfl | rfl <;> simp
  starts := [⟨true, rfl⟩]
  allStarts := by
    rintro ⟨x, hx⟩
    change x = true at hx
    subst x
    simp

private theorem operandSubtree (a : G.App) (j : Fin a.rule.op.arity) :
    Subtree (a.args j) (a.rule.op.eval a.args) := by
  rcases a with ⟨r, hr, xs⟩
  rcases hr with rfl | rfl
  · exact ranked_operand 0 xs j
  · exact ranked_operand 1 xs j

private def accepts (t : Tree) : Bool :=
  (presentation.compile (valueCover G t operandSubtree)).run

private def leaf : Tree := .node 0 []

example : accepts (.node 1 [leaf, leaf]) = true := by decide
example : accepts leaf = false := by decide
example : accepts (.node 1 [leaf, .node 7 []]) = false := by decide
example : accepts (.node 1 [leaf]) = false := by decide

example : (.node 1 [leaf, leaf] : Tree) ∈ G.lang :=
  (accepts_tree presentation _ operandSubtree).mp (by decide)
