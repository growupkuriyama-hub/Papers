import P13.MCFGExactChunkPlan

open P13 P13.MCFG P13.MCFG.Chunk P13.MCFG.Record P11.FixedTyping

private def pos (a : Char) (as : List Char) : PosWord Char :=
  ⟨FreeMonoid.ofList (a::as),fun h => List.cons_ne_nil a as (FreeMonoid.ofList.injective h)⟩

private def block : PosWord Char := pos 'a' ['b']
private def oldNew : Span Char := .replaced ⟨[1,3],0⟩ block (pos '#' [])
private def spans : List (Span Char) :=
  "babab".toList.map Span.literal ++ [oldNew] ++ "ababa".toList.map Span.literal

private theorem plan : Nonempty (ExactPlan block 12 2 9 (group spans)) :=
  exact_plan_for_spans block 12 2 (by decide) spans 9 (by decide) (by decide) (by decide)

example : ∃ P : ExactPlan block 12 2 9 (group spans),
    (∀ x∈P.donors, 9≤x.start ∧ x.start+x.length≤21) ∧
    body block.val true P.cells=FreeMonoid.ofList "babab#ababa".toList ∧
    ∃ t ≥ 4, block.val^12=block.val^(moved P.cells+1)*block.val^t := by
  obtain ⟨P⟩ := plan
  exact ⟨P,P.bounds_of_mem,P.raw,P.band.gathered_head (by decide)⟩
