import P11.TwoTrackWalkPhases

open P11.Complexity.WorkTape.TwoTrack
open Outgoing

example {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    ¬ Continues inp k (CommandLoop.resume walkDriver inp 2
      (arithReturn 2 compareTarget cmpBlock true i b t) a) := by
  intro h
  cases (cmp_handoff inp i b t true a).mp h

example {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin 2) :
    Continues inp k (CommandLoop.resume walkDriver inp 0
      (arithReturn 0 decrement decBlock false i b t) a) ↔ SiteAccepts inp k 1 i b t :=
  dec_handoff inp i b t false a
