import P11.TwoTrackWalkTimed

open P11.Complexity.WorkTape.TwoTrack.Outgoing

example : arcBoundaryCost 10 4=4550 := by decide
example : advanceCost 10 4=4684 := by decide
example : walkCost 10 4 3=14710 := by decide
example (n w m : ℕ) :
    walkCost n w (m+1)=walkCost n w m+(arithCost w+advanceCost n w+1) := by
  simp only [walkCost,Nat.succ_mul]
  omega
