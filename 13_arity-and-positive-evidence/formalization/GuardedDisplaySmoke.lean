import P13.GuardedGroupBound

open P13.OneHole P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

private def grammar : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩

private def leaf (c : Char) : Parse grammar () := .leaf (a:=c) trivial
private def fork (p q : Parse grammar ()) : Parse grammar () := .fork trivial p q
private def ab := fork (leaf 'a') (leaf 'b')
private def p := fork (leaf 'x') (fork ab (fork ab (fork ab (leaf 'y'))))
private def block := FreeMonoid.ofList "ab".toList

-- A display in source coordinates consists of two sites and one gap.
private def plan : DisplayPlan p block 1 where
  left i := if i=0 then 1 else 5
  right i := if i=0 then 3 else 7
  site i _ := ParseChange.unchanged p _ _
  gap i _ := ParseChange.unchanged p _ _
  middle _ := block
  site_eq := by
    intro i _
    cases i <;> rfl
  gap_eq := by
    intro i hi
    have : i=0 := by omega
    subst i
    rfl
  site_order := by
    intro i _
    by_cases hi : i=0 <;> simp [hi]
  gap_order := by
    intro i hi
    have : i=0 := by omega
    subst i
    decide

example : ∃ d : ParseChange p 1 7, FreeMonoid.ofList d.factor=displayed block [block] := by
  obtain ⟨d,hd⟩ := plan.segment 0 1 (by decide)
  exact ⟨d,hd⟩

-- Even a longer display cannot hide a separate cost on any gap.
example : (displayed block [block,block]).length≤3*(2+2) :=
  displayed_len_bound block [block,block] 2 (by simp [block])

#check @ranked_guarded_display
#check @guarded_group_bound
