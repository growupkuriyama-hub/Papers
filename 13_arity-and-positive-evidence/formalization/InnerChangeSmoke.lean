import P13.GuardedInnerWord

open P13.OneHole P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod CutFrontier

private def G : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩
private def leaf (c : Char) : Parse G () := .leaf (a:=c) trivial
private def fork (p q : Parse G ()) : Parse G () := .fork trivial p q
private def q := fork (leaf 'a') (leaf 'b')
private def C : ParseContext G () () := .right trivial (leaf 'x') .hole
private def D : ParseContext G () () := .right trivial (leaf 'x') (.right (Y:=()) trivial (leaf 'a') .hole)
private def p := C.plug q
private def new := fork (leaf 'c') (leaf 'd')
private def loc : Located G := (2,⟨(),⟨leaf 'b',new⟩⟩)

private def edit : ParseChange p 2 3 where
  edits := [loc]
  sorted := List.pairwise_singleton _ _
  inside := by
    intro v h
    have e := List.mem_singleton.mp h
    subst v
    decide
  actual := by
    intro v h
    have e := List.mem_singleton.mp h
    subst v
    exact ⟨D,rfl,rfl⟩

-- Length changes on the inner occurrence do not disturb its
-- exact changed factor when the ambient prefix is removed.
example : ∃ d : ParseChange q 1 2, d.factor="cd".toList := by
  obtain ⟨d,hd⟩ := edit.restrict_to_context C rfl (by decide) (by decide) (by decide)
  exact ⟨d,hd.trans rfl⟩

#check @GuardedFrame.inner_grid
#check @GuardedFrame.short_word
