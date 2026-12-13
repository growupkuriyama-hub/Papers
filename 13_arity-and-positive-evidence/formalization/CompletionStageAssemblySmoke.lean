import P13.CompletionUnmarkedBound

open P13 P13.Completion P11.FixedTyping

private def pos (a : Char) : PosWord Char :=
  ⟨FreeMonoid.ofList [a],fun h => List.cons_ne_nil a [] (FreeMonoid.ofList.injective h)⟩
private def x : Tuple Char 1 := fun _ => pos 'a'

private def slots : List (MarkedSegment Char Bool) :=
  [.slot {true} [.fixed (FreeMonoid.of 'z'),.run (pos 'a') 0,.fixed 1],
   .literal '#',.slot {false} [.fixed (FreeMonoid.of 'c')]]


open P13.MCFG P13.MCFG.Record P13.MCFG.TreeFrame

private def singleton (c : Char) : ProtectedTape x (FreeMonoid.of c) :=
  ⟨[.letter c],rfl,by simp [NoComponent]⟩

private def pre : ProtectedTape x ((pos 'a').val^4) :=
  ⟨[.letter 'a',.letter 'a',.letter 'a',.letter 'a'],rfl,by simp [NoComponent]⟩

private def grouped : SegmentsTape x slots :=
  .slot (.cons (.fixed (singleton 'z'))
    (.cons (.run pre [.hole 0] rfl (singleton 'a'))
      (.cons (.fixed ⟨[],rfl,by simp [NoComponent]⟩) .nil)))
    (.letter (singleton '#') (.slot (.cons (.fixed (singleton 'c')) .nil) .nil))

private def revised : Tuple Char 1 := fun _ => pos 'X'

private def alignment : SpanFilling x revised :=
  ⟨fun _ => [.replaced ⟨[],0⟩ (pos 'a') (pos 'X')],fun _ => rfl,fun _ => rfl⟩

example : ∃ F : StageLayout grouped 0, ∃ Y : RunStage F.frame,
    Y.raw.toList="zaaaaXa#c".toList ∧ (∑ i, (Y.residues i).val.length)≤7 := by
  obtain ⟨F⟩ := exists_stageLayout grouped (by decide : grouped.selected.length=0+1)
  have hb (i : Fin 1) : (F.entry i).1.block.val.length≤1 := by
    rw [F.entry_names]
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    change (pos 'a').val.length≤1
    decide
  obtain ⟨plans⟩ := F.plans_exist alignment 1 hb
  obtain ⟨Y,hY,hlen,_⟩ := F.stage_exists plans (by decide) (by decide :
    (∑ i, spanMass (alignment.spans i))≤1)
  exact ⟨F,Y,by rw [hY]; decide,hlen⟩
