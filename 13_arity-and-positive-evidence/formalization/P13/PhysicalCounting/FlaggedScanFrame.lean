import P13.PhysicalCounting.FlaggedSurveyExact

/-! Read-only register footprint for embedding a completed survey
in a counting round. These columns exclude the three writeable
outer fields as well as all inner-walk work and the goal copy. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide

def ReadOnlySurveyCol {C : ℕ} (L : FlaggedSurveyLayout C) (k : Fin C) : Prop :=
  OutsideEdgeWork L.scan.walk.edge k ∧ k∉L.scan.walk.mutables ∧ k≠L.scan.walk.goal ∧
    k≠L.scan.remaining ∧ k≠L.scan.count ∧ k≠L.flag

def SurveyKeeps {C : ℕ} (L : FlaggedSurveyLayout C) (ws zs : List (Row C)) : Prop :=
  ∀ k, ReadOnlySurveyCol L k → column k zs=column k ws

theorem SurveyKeeps.refl {C : ℕ} (L : FlaggedSurveyLayout C) (ws : List (Row C)) :
    SurveyKeeps L ws ws := fun _ _ => rfl

theorem SurveyKeeps.trans {C : ℕ} {L : FlaggedSurveyLayout C} {ws zs us : List (Row C)}
    (h : SurveyKeeps L ws zs) (h' : SurveyKeeps L zs us) : SurveyKeeps L ws us :=
  fun k hk => (h' k hk).trans (h k hk)

theorem SurveyKeeps.of_walk {C : ℕ} {L : FlaggedSurveyLayout C} {ws zs : List (Row C)}
    (h : WalkKeeps L.scan.walk ws zs) : SurveyKeeps L ws zs :=
  fun k hk => h k hk.1 hk.2.1

theorem SurveyKeeps.of_remaining_update {C : ℕ} {L : FlaggedSurveyLayout C} {ws zs : List (Row C)}
    (h : ∀ k,k≠L.scan.remaining→column k zs=column k ws) : SurveyKeeps L ws zs :=
  fun k hk => h k hk.2.2.2.1

theorem SurveyKeeps.of_count_update {C : ℕ} {L : FlaggedSurveyLayout C} {ws zs : List (Row C)}
    (h : ∀ k,k≠L.scan.count→column k zs=column k ws) : SurveyKeeps L ws zs :=
  fun k hk => h k hk.2.2.2.2.1

theorem SurveyKeeps.of_hit {C : ℕ} {L : FlaggedSurveyLayout C} {ws zs : List (Row C)}
    (h : ∀ k,OutsideEdgeWork L.scan.walk.edge k → k∉L.scan.walk.mutables →
      k≠L.flag → column k zs=column k ws) : SurveyKeeps L ws zs :=
  fun k hk => h k hk.1 hk.2.1 hk.2.2.2.2.2

theorem SurveyKeeps.seed {C : ℕ} (L : FlaggedSurveyLayout C) (ws : List (Row C)) :
    SurveyKeeps L ws (seedCopies L.scan ws).2.2 := by
  intro k hk
  have hc : k≠L.scan.walk.current := fun h => hk.2.1 (by simp [OracleWalkLayout.mutables,h])
  have hd : k≠L.scan.walk.goal := hk.2.2.1
  have hf : k≠L.scan.walk.fuel := fun h => hk.2.1 (by simp [OracleWalkLayout.mutables,h])
  unfold seedCopies
  rw [other_column .copy _ _ _ false _ hf,other_column .copy _ _ _ false _ hd,
    other_column .copy _ _ _ false _ hc]

end P13.Diagnostics.Indexed.PhysicalAdapter
