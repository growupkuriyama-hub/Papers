import P13.CompletionRunSchedule

open P13 P13.Completion P11.FixedTyping

private def pos (a : Char) : PosWord Char :=
  ⟨FreeMonoid.ofList [a],fun h => List.cons_ne_nil a [] (FreeMonoid.ofList.injective h)⟩
private def x : Tuple Char 1 := fun _ => pos 'a'

private def slots : List (MarkedSegment Char Bool) :=
  [.slot {true} [.fixed (FreeMonoid.of 'z'),.run (pos 'a') 0,.fixed 1],
   .literal '#',.slot {false} [.fixed (FreeMonoid.of 'c')]]

private def flat : List (List (Token Char 1)) :=
  [[.letter 'z'],[.letter 'a',.letter 'a',.letter 'a',.letter 'a'],[.hole 0],
   [.letter 'a'],[],[.letter '#'],[.letter 'c']]

private theorem spelled : RunRows x (slots.flatMap MarkedSegment.pieces) flat := by
  apply RunRows.of_map
  rfl

private theorem protectedRows : ProtectedRows (slots.flatMap MarkedSegment.pieces) flat := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))
  all_goals simp [NoComponent]

example : ∃ P : SegmentsTape x slots, P.rows=flat :=
  group_segments slots spelled protectedRows

example : headIds flat.flatten=[0] := by decide

example : ∃ P : SegmentsTape x slots, P.rows=flat ∧ P.selected.length=1 ∧
    (foldSchedule P.events).2.map Prod.fst=P.selected := by
  obtain ⟨P,hP⟩ := group_segments slots spelled protectedRows
  refine ⟨P,hP,?_,(foldSchedule_ids _).trans P.event_ids⟩
  rw [P.selected_count,hP]
  decide
