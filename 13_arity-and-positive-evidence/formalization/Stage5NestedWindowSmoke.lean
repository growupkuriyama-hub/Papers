import P13.Stage5NestedWindow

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

#check @P13.OneHole.Stage5.single_nested_step
#check @P13.OneHole.Stage5.local_period_nested_cutoff

-- A minimum is taken in this selected physical window, then can be
-- reused as a change in the larger interval with a larger budget.
example : ∃ w : CopyChange p 1 2 1 2 2,
    (∀ u : CopyChange p 1 2 1 2 2,w.val.imageRank s≤u.val.imageRank s) ∧
    ∃ v : CopyChange p 1 2 0 3 5,v.val.imageRank s=w.val.imageRank s := by
  obtain ⟨q,_⟩ := aligned_one_copy (p:=p) A s ['x'] ['y'] (R:=3) (K:=1) (B:=2) (cap:=2)
    rfl (by decide) (by decide) (by decide)
  obtain ⟨w,hw⟩ := CopyChange.min_rank s ⟨q⟩
  exact ⟨w,hw,w.weaken (by decide) (by decide) (by decide),rfl⟩
