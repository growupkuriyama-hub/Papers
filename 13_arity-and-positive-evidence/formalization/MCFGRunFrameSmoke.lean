import P13.MCFGRunFrame

open P13 P13.MCFG.Record P13.Completion P11.FixedTyping

private def letters (s : String) : Word Char := FreeMonoid.ofList s.toList

private def pos (c : Char) (rest : List Char) : PosWord Char :=
  ⟨FreeMonoid.ofList (c::rest),fun h => List.cons_ne_nil c rest (FreeMonoid.ofList.injective h)⟩

private def frame : RunFrame Char 1 2 :=
  RunFrame.protected [] (fun i => if i=0 then pos 'a' [] else pos 'b' [])
    (fun i => if i=0 then [.hole 0,.letter 'a',.letter '#'] else [.hole 1,.letter 'b'])

private def stage : RunStage frame where
  residues i := if i=0 then pos 'x' ['a','z'] else pos 'y' ['b']
  cells i := if i=0 then [.plain (letters "x"),.donor 1 2 (letters "z")]
    else [.donor (letters "y") 1 1]
  exterior i := if i=0 then letters "#" else 1
  spells := fun i => by
    have hi : i=0 ∨ i=1 := by
      by_cases hz : i.val=0
      · exact .inl (Fin.ext hz)
      · apply Or.inr
        apply Fin.ext
        change i.val=1
        have hb := i.isLt
        omega
    rcases hi with rfl | rfl <;> rfl

example : stage.raw=letters "aaaaxaaaza#bbbbybbb" := by
  apply FreeMonoid.toList.injective
  decide

example : (frame.layout.context stage.residues).fill (heads frame.blocks stage.extra)=
    letters "aaaaaaxaza#bbbbbybb" := by
  apply FreeMonoid.toList.injective
  decide

example : stage.extra 0=2 ∧ stage.extra 1=1 := by decide

example : stage.raw.length=
    ((frame.layout.context stage.residues).fill (heads frame.blocks stage.extra)).length := by decide
