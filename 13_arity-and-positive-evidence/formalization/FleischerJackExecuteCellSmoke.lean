import P13.PhysicalCounting.FleischerJackExecuteCell

open P13.Diagnostics P13.Diagnostics.Indexed.PhysicalAdapter

-- Every routing kind matches the typed numeric job it implements.
#guard fjTypedJobRoute (.dead : FleischerJack.CellRead 3 2) == .dead
#guard fjTypedJobRoute (.reset 2 : FleischerJack.CellRead 3 2) == .reset
#guard fjTypedJobRoute (.advance 2 1 1 : FleischerJack.CellRead 3 2) == .advance

private def accept2 (q : ℕ) := q==2
private def go (q a : ℕ) := (q+a)%3

-- Final/nonfinal branches distinguish both reset and advance.
#guard (FleischerJack.NumericJob.reset 2).result 3 1 go accept2 == 4
#guard (FleischerJack.NumericJob.reset 1).result 3 1 go accept2 == 0
#guard (FleischerJack.NumericJob.advance 2 1 1).result 3 1 go accept2 == 0
#guard (FleischerJack.NumericJob.advance 1 1 1).result 3 1 go accept2 == 8
