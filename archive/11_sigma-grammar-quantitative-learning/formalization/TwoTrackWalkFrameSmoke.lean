import P11.TwoTrackWalkFrame

open P11.Complexity.WorkTape.TwoTrack
open Outgoing

example {N b W k : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) (aux : ℕ → Symbol)
    (rows : List (Wide.Row C)) (hr : Wide.Rows aux (b+1) rows) (hl : rows.length=W)
    (i : Fin (Wide.graphSize s t+2)) (B : BankAt N b W) (hk : b+1+C*W≤k)
    (hcap : Wide.graphSize s t<2^W)
    (w : List (Fin 2)) (v : Config framedSize (Wide.graphSize s t))
    (h : FirstExit framedWalk (Wide.graphInput (Wide.graphArc A) s t) framedExit
      (framedStart aux i b B.tape) w v)
    (hs : BoundedTrace framedWalk (Wide.graphInput (Wide.graphArc A) s t) (2*k+1)
      (framedStart aux i b B.tape) w) :
    head v=2*b := by
  obtain ⟨i',B',rfl,_,_⟩ := framed_banks_at_return A s t aux rows hr hl i B hk hcap h hs
  rfl
