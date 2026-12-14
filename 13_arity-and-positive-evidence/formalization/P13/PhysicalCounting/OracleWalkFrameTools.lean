import P13.PhysicalCounting.OracleWalkReports

/-! Caller-owned columns for a prepared walk do not alias either
the raw edge work area or a mutable walk register. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (payload marker)

def WalkKeeps {C : ℕ} (L : OracleWalkLayout C) (old new : List (Row C)) : Prop :=
  ∀ k, OutsideEdgeWork L.edge k → k∉L.mutables → column k new=column k old

theorem WalkKeeps.refl {C : ℕ} (L : OracleWalkLayout C) (ws : List (Row C)) : WalkKeeps L ws ws :=
  fun _ _ _ => rfl

theorem WalkKeeps.trans {C : ℕ} {L : OracleWalkLayout C} {ws zs us : List (Row C)}
    (h : WalkKeeps L ws zs) (h' : WalkKeeps L zs us) : WalkKeeps L ws us :=
  fun k h₀ h₁ => (h' k h₀ h₁).trans (h k h₀ h₁)

theorem same_rows {C : ℕ} {t : ℕ→Symbol} {b : ℕ} {ws zs : List (Row C)}
    (h : Rows t b ws) (h' : Rows t b zs) (hlen : ws.length=zs.length) :
    ws=zs := by
  induction h generalizing zs with
  | nil =>
    cases zs with
    | nil => rfl
    | cons z zs => simp at hlen
  | @cons b w ws hw hs ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      cases h' with
      | cons hz hzs =>
        have eqHead : w=z := funext (fun k => congrArg Prod.snd ((hw k).symm.trans (hz k)))
        exact congrArg₂ List.cons eqHead (ih hzs (Nat.succ.inj hlen))

def bankTape {q n : ℕ} : Config q n→Option (ℕ→Symbol)
  | some (some (_,_,_,t)) => some t
  | _ => none

theorem reported_tape {C n : ℕ} (L : OracleWalkLayout C) (site : Fin 4) (flag : Fin 2)
    (j : ℕ) (t : ℕ→Symbol) (q : Fin 4) (cfg : Config L.control n)
    (h : walkReportedResult L site flag j t=.regular q cfg) : bankTape cfg=some t := by
  unfold walkReportedResult at h
  split at h
  · cases h
    rfl
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · split at h
      · cases h; rfl
      · split at h <;> cases h

end P13.Diagnostics.Indexed.PhysicalAdapter
