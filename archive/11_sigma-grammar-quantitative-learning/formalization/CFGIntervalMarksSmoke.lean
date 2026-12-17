import P11.CFGIntervalMarks

open P11.FixedTyping.BinaryCFG

private def g : P11.FixedTyping.BinaryCFG Unit Nat where
  initial := Set.univ
  terminal := fun _ _ => True
  single := fun _ _ => True
  pair := fun _ _ _ => True

private def two : Parse g () :=
  .fork (Y := ()) (Z := ()) trivial (.leaf (a := 0) trivial) (.leaf (a := 1) trivial)

private def four : Parse g () := .fork (Z := ()) trivial two (.unit trivial two)

example : four.markedCount (fun i => decide (i=8 ∨ i=10)) 7 = 2 := by decide
example : four.markedCount (fun i => decide (i=6 ∨ i=11)) 7 = 0 := by decide

example :
    ∃ (Y : Unit) (q : Parse g Y) (c : ParseContext g Y ()),
      c.plug q = four ∧
      1 ≤ q.markedCount (fun _ => true) (7+c.prefixWord.length) ∧
      q.markedCount (fun _ => true) (7+c.prefixWord.length) ≤ 2 :=
  four.balanced_marked_subtree (fun _ => true) (by decide) 7 (by decide)
