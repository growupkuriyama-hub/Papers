import P13.PhysicalCounting.FleischerJackJobRoute

open P11.Complexity.WorkTape.TwoTrack.Wide
open P13.Diagnostics.Indexed.PhysicalAdapter

private def vars (p a : ℕ) : BankNumbers := fun k =>
  if k=fjOutRowCol then p else if k=fjOutLabelCol then a
  else if k=fjResetLabel0 then 6 else if k=fjResetLabel1 then 7
  else if k=fjStateLayerCol then (p-1)%3 else if k=fjLabelLayerCol then a%3
  else if k=fjLastLayerCol then 2 else 0

private def selected (p a : ℕ) : FjJobRoute :=
  fjJobGuards.select ([0,1,2].map fun j => fun k => (vars p a k).testBit j)

#guard selected 0 7 == .dead
#guard selected 5 4 == .advance
#guard selected 5 3 == .dead
#guard selected 6 5 == .dead
#guard selected 7 6 == .reset
#guard selected 7 7 == .reset
