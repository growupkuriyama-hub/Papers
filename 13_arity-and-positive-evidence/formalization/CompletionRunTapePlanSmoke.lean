import P13.CompletionRunTapePlan

open P13 P13.Completion P13.MCFG P13.MCFG.Record P11.FixedTyping

private def pos (a : Char) (cs : List Char) : PosWord Char :=
  ⟨FreeMonoid.ofList (a::cs),fun h => List.cons_ne_nil a cs (FreeMonoid.ofList.injective h)⟩

private def block : PosWord Char := pos 'a' ['b']
private def before (i : Fin 2) : PosWord Char :=
  if i=0 then pos 'b' ['a','b','a','b'] else pos 'a' ['b','a','b','a']

private def unchanged : SpanFilling before before where
  spans i := (before i).val.toList.map Span.literal
  old i := by rw [Span.render_literal,FreeMonoid.ofList_toList]
  new i := by rw [Span.render_literal,FreeMonoid.ofList_toList]

private def row : List (Token Char 2) :=
  [.letter 'a',.hole 0,.letter 'a',.letter 'b',.hole 1,.letter 'b']

private theorem original : spelling before row=block.val^7 := by
  apply FreeMonoid.toList.injective
  decide

example : ∃ P : RunTapePlan block 12 2 8 unchanged row,
    P.retained.map Retained.token=row ∧
    body block.val true P.band.cells=spelling before row ∧ moved P.band.cells≤7 := by
  obtain ⟨P⟩ := interior_tape_plan block 6 2 (by decide) unchanged row original
  exact ⟨P,P.tokens,P.raw,P.head_fits⟩
