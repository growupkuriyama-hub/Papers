import P13.OneHoleCompletion

open P13.Completion P13.OneHole P13.MCFG P11.FixedTyping P11.FixedTyping.BinaryCFG

private def grammar : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩
private def leaf (c : Char) : Parse grammar () := .leaf (a:=c) trivial
private def ab : Parse grammar () := .fork trivial (leaf 'a') (leaf 'b')
private def edge (x : Bool) (c : Char) (y : Bool) : Prop :=
  (x=false ∧ c='a' ∧ y=true) ∨ (x=true ∧ c='b' ∧ y=false)

-- The accepted word needs both state changes; there is no
-- epsilon edge or zero-height accepting derivation.
private theorem run : Path edge false ab.yield false :=
  .cons (r:=true) (by simp [edge]) (.cons (r:=false) (by simp [edge]) (.nil _))

example : ∃ p : Parse grammar (), Path edge false p.yield false ∧ p.yield.length≤2 ∧ p.height≤4 :=
  BinaryRunProduct.shorter_annotated_parse ab run

#check @shortest_completion_slot
#check @exists_one_completion_bound
