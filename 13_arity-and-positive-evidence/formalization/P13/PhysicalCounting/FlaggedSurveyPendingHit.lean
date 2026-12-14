import P13.PhysicalCounting.FlaggedSurveyPending

/-! Compose the hit probe and conditional store on an actual accepting
branch. No nondeterministic choice is hidden in these deterministic
sites, including the move that returns at a different work head. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem flagged_pending_hit_transfer_uniform_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (geom : OracleWalkGeometry L.scan.walk n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (old : Bool)
    (bank : WalkBank L.scan.walk n m b w width (.finish g g) ws)
    (hTarget : value (column L.target ws)=q.val)
    (hOld : value (column L.flag ws)=(if old then 1 else 0))
    (hFlag : OutsideEdgeWork L.scan.walk.edge L.flag ∧ L.flag∉L.scan.walk.mutables)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    let hit := surveyProbeTest L.mode (ordinalEdge d) g q
    ∃ z zs, Rows z (origin+1) zs ∧ zs.length=width ∧
      z origin=marker ∧ z cap=marker ∧
      value (column L.flag zs)=(if old || hit then 1 else 0) ∧
      (∀ k,OutsideEdgeWork L.scan.walk.edge k → k∉L.scan.walk.mutables →
        k≠L.flag → column k zs=column k ws) ∧
      (∀ last, FlaggedPending L x cap last 6 origin t ↔ FlaggedPending L x cap last 10 origin z) := by
  let cap := origin+1+C*width
  let hit := surveyProbeTest L.mode (ordinalEdge (b:=b) d) g q
  obtain ⟨u,v,out,f,hCopy,hMove,hCompare,hData,hN,hLeft,hRight,hFrame⟩ :=
    flagged_survey_probe_reports_on L geom d x hx g q origin t ws bank hTarget hl hw hr
  have hToCmp (last : Config (12*L.control) N) :
      FlaggedPending L x cap last 6 origin t ↔ FlaggedPending L x cap last 8 origin v := by
    cases hm : L.mode with
    | matchingVertex =>
      rw [hm] at hMove
      subst v
      exact flagged_pending_next_iff L x 6 8 origin cap _ t u f last hCopy
        (arithmetic_blind _ x) (fun a => by simp [flaggedReportedResult,flaggedSurveyBranch,hm])
    | stutteringNeighbour =>
      rw [hm] at hMove
      have h1 := flagged_pending_next_iff L x 6 7 origin cap _ t u f last hCopy
        (arithmetic_blind _ x) (fun a => by simp [flaggedReportedResult,flaggedSurveyBranch,hm])
      have h2 := flagged_pending_next_iff L x 7 8 origin cap _ u v 0 last hMove
        (survey_aligned_block_blind _ x) (fun _ => rfl)
      exact h1.trans h2
  have hOldOut := (congrArg value (hFrame L.flag hFlag.1 hFlag.2)).trans hOld
  have hOnePair : (L.scan.walk.edge.one,1)∈L.scan.walk.constants n m b w := by simp [OracleWalkLayout.constants]
  have hOneSafe := geom.constantsSafe _ hOnePair
  have hOne := (congrArg value (hFrame L.scan.walk.edge.one hOneSafe.1 hOneSafe.2)).trans
      (bank.fixed _ hOnePair)
  have hStore := flagged_survey_store_bit L x origin v out old hit hOne hOldOut hLeft hData (by rwa [hN])
  obtain ⟨z,zs,hSet,hRows,hLen,hValue,hKeep,hL,hEnd⟩ := hStore
  rw [hN] at hLen hEnd hSet
  refine ⟨z,zs,hRows,hLen,hL,hEnd,hValue,fun k hk hm hn => (hKeep k hn).trans (hFrame k hk hm),?_⟩
  intro last
  cases he : hit with
  | false =>
    have hEqual : z=v := by simpa only [he,Bool.false_eq_true,if_false] using hSet
    subst z
    have hh : flagLabel (!(surveyProbeTest L.mode (ordinalEdge (b:=b) d) g q))=1 := by
      change flagLabel (!hit)=1
      rw [he]; rfl
    rw [hh] at hCompare
    exact (hToCmp last).trans (flagged_pending_next_iff L x 8 10 origin cap _ v v 1 last hCompare
      (compare_block_blind _ _ x) (fun _ => rfl))
  | true =>
    have hh : flagLabel (!(surveyProbeTest L.mode (ordinalEdge (b:=b) d) g q))=0 := by
      change flagLabel (!hit)=0
      rw [he]; rfl
    rw [hh] at hCompare
    obtain ⟨f,hSet⟩ : ∃ f, Block.Report (L.block 9) x cap origin v f origin z (4*(C*width)+3) := by
      simpa only [he,if_true] using hSet
    have h1 := flagged_pending_next_iff L x 8 9 origin cap _ v v 0 last hCompare
      (compare_block_blind _ _ x) (fun _ => rfl)
    have h2 := flagged_pending_next_iff L x 9 10 origin cap _ v z f last hSet
      (arithmetic_blind _ x) (fun _ => rfl)
    exact (hToCmp last).trans (h1.trans h2)


theorem flagged_pending_hit_transfer_uniform {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (geom : OracleWalkGeometry L.scan.walk n m b w width) (d : Fin n→Fin m→Fin n)
    (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (old : Bool)
    (bank : WalkBank L.scan.walk n m b w width (.finish g g) ws)
    (hTarget : value (column L.target ws)=q.val)
    (hOld : value (column L.flag ws)=(if old then 1 else 0))
    (hFlag : OutsideEdgeWork L.scan.walk.edge L.flag ∧ L.flag∉L.scan.walk.mutables)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.stateFits d
    let cap := origin+1+C*width
    let hit := surveyProbeTest L.mode (ordinalEdge d) g q
    ∃ z zs, Rows z (origin+1) zs ∧ zs.length=width ∧
      z origin=marker ∧ z cap=marker ∧
      value (column L.flag zs)=(if old || hit then 1 else 0) ∧
      (∀ k,OutsideEdgeWork L.scan.walk.edge k → k∉L.scan.walk.mutables →
        k≠L.flag → column k zs=column k ws) ∧
      (∀ last, FlaggedPending L x cap last 6 origin t ↔ FlaggedPending L x cap last 10 origin z) :=
  flagged_pending_hit_transfer_uniform_on L geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g q origin t ws old bank hTarget hOld hFlag hl hw hr

theorem flagged_pending_hit_transfer {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (geom : OracleWalkGeometry L.scan.walk n m b w width) (d : Fin n→Fin m→Fin n)
    (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (old : Bool) (last : Config (12*L.control) (n*(m*w)))
    (bank : WalkBank L.scan.walk n m b w width (.finish g g) ws)
    (hTarget : value (column L.target ws)=q.val)
    (hOld : value (column L.flag ws)=(if old then 1 else 0))
    (hFlag : OutsideEdgeWork L.scan.walk.edge L.flag ∧ L.flag∉L.scan.walk.mutables)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.stateFits d
    let cap := origin+1+C*width
    let hit := surveyProbeTest L.mode (ordinalEdge d) g q
    ∃ z zs, Rows z (origin+1) zs ∧ zs.length=width ∧
      z origin=marker ∧ z cap=marker ∧
      value (column L.flag zs)=(if old || hit then 1 else 0) ∧
      (∀ k,OutsideEdgeWork L.scan.walk.edge k → k∉L.scan.walk.mutables →
        k≠L.flag → column k zs=column k ws) ∧
      (FlaggedPending L x cap last 6 origin t ↔ FlaggedPending L x cap last 10 origin z) := by
  obtain ⟨z,zs,hData,hLen,hLeft,hRight,hBit,hKeep,h⟩ :=
    flagged_pending_hit_transfer_uniform L geom d g q origin t ws old bank hTarget hOld hFlag hl hw hr
  exact ⟨z,zs,hData,hLen,hLeft,hRight,hBit,hKeep,h last⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
