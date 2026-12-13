import P13.LocalPeriodBound

open P13.OneHole P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

private def grammar : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩

private def leaf (c : Char) : Parse grammar () := .leaf (a:=c) trivial
private def fork (p q : Parse grammar ()) : Parse grammar () := .fork trivial p q
private def ab := fork (leaf 'a') (leaf 'b')
private def p := fork (leaf 'x') (fork ab (fork ab (fork ab (leaf 'y'))))
private def A : PosWord Char := ⟨FreeMonoid.ofList "ab".toList,by intro h; have he := congrArg FreeMonoid.length h; change 2=0 at he; omega⟩
private def s : PosWord Char →ₙ* ℕ := ⟨fun _ => 1,by simp⟩

-- In a window starting after the first copy, the two cuts of the
-- unchanged representative are physical copy boundaries.
example : ∃ w : CopyChange p 1 2 1 2 2,
    w.val.imageRank s=(P13.ImageReturn.image (s A : WithOne ℕ)).ncard :=
  aligned_one_copy A s ['x'] ['y'] (R:=3) rfl (by decide) (by decide) (by decide)

example : levelGamma 2 5 2 = 380 := by decide

#check @window_drop
#check @local_period_cutoff
