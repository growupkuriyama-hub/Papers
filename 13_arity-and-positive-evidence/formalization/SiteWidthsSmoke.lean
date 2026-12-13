import P13.WideForkCount
import P13.PeriodCutWidths

open P13.OneHole P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

private def grammar : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩

private def leaf (c : Char) : Parse grammar () := .leaf (a:=c) trivial
private def fork (p q : Parse grammar ()) : Parse grammar () := .fork trivial p q
private def tree : Parse grammar () :=
  .unit (Y:=()) trivial (fork (fork (leaf 'a') (leaf 'b')) (fork (leaf 'a') (leaf 'b')))

example : wideForkCount 2 tree=3 := by decide
example : wideForkCount 3 tree=1 := by decide
example : (wideForks 2 tree).length=3 := (wideForks_count tree 2).trans (by decide)
example : (wideForks 2 tree).Pairwise WideFork.beforeOrAbove := wideForks_pairwise tree 2

-- Delete two letters beginning halfway through a copy, not at a
-- copy boundary. The result is exactly the shorter word.
example : (powerWord ['a','b'] 3).take 1++(powerWord ['a','b'] 3).drop 3="abab".toList := by
  exact drop_whole_periods ['a','b'] (R:=3) (i:=1) (d:=1) (by decide)
