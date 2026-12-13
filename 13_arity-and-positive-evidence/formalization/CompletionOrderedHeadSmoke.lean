import P13.CompletionOrderedHeads

open P13 P13.Completion P13.MCFG.Record P11.FixedTyping

private def charPos (a : Char) : PosWord Char :=
  ⟨FreeMonoid.ofList [a],fun h => List.cons_ne_nil a [] (FreeMonoid.ofList.injective h)⟩

private def blocks (i : Fin 2) : PosWord Char := if i=0 then charPos 'a' else charPos 'b'
private def extras (i : Fin 2) : ℕ := if i=0 then 1 else 0
private def s : PosWord Char →ₙ* ℕ :=
  ⟨fun _ => 1,fun _ _ => by simp⟩

private def ps : List (MarkedSegment Char ℕ) :=
  [.slot {1} [.run (blocks 0) 0],.literal '#',
   .slot Set.univ [.run (blocks 1) 0]]

private def op : OpenSegments blocks extras ps :=
  .slot {1} (.cons (.head 0 0 (by decide)) .nil)
    (.letter '#' (.slot Set.univ (.cons (.head 1 0 (by decide)) .nil) .nil))

example : headIds (op.recipe.flatMap Segment.tokens)=List.finRange 2 := by decide

private theorem ok : ∀ p∈ps, p.OK s s 1 := by
  intro p hp
  simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨⟨positivePower (blocks 0) 5,rfl,by simp [s]⟩,?_⟩
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact ⟨by decide,rfl,rfl⟩
  · trivial
  · refine ⟨⟨positivePower (blocks 1) 5,rfl,Set.mem_univ _⟩,?_⟩
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact ⟨by decide,rfl,rfl⟩

example : Nonempty (Occurrence s (ps.map MarkedSegment.atom) (markedWord ps) (heads blocks extras)) :=
  op.checked_occurrence s s 1 ok (by decide)

-- Changing the index order is not an equivalent recipe.
example : headIds ([Token.hole (1 : Fin 2),Token.letter '#',Token.hole 0] :
    List (Token Char 2)) ≠ List.finRange 2 := by decide
