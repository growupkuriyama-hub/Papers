import P11.TwoTrackCensusFrame

open P11.Complexity.WorkTape.TwoTrack
open SurveyTape Flagged
open Wide (column)

example {N b W : ℕ} {B V : Bank N b W} (h : Protected B V) :
    column sourceSlot V.rows=column sourceSlot B.rows ∧
    column depthSlot V.rows=column depthSlot B.rows ∧
    column querySlot V.rows=column querySlot B.rows ∧
    column roundSlot V.rows=column roundSlot B.rows ∧
    column priorSlot V.rows=column priorSlot B.rows :=
  ⟨h _ (by decide) (by decide) (by decide) ⟨0,rfl⟩,
    h _ (by decide) (by decide) (by decide) ⟨1,rfl⟩,
    h _ (by decide) (by decide) (by decide) ⟨5,rfl⟩,
    h _ (by decide) (by decide) (by decide) ⟨6,rfl⟩,
    h _ (by decide) (by decide) (by decide) ⟨7,rfl⟩⟩

example (rs : List (Wide.Row slots)) : column priorSlot (compareCount.effect rs).2=column priorSlot rs :=
  count_comparison_preserves rs priorSlot
