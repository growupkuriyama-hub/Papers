import P13.PhysicalCounting.FlaggedSurveyControl

/-! Two concrete hit predicates for a selected, proven-reachable
ordinal. The final check compares against the target; a round
checks a stuttering edge using one prepared oracle call. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def surveyProbeTest {v : ℕ} (mode : SurveyTestMode) (e : Fin v→Fin v→Bool) (g q : Fin v) : Bool :=
  match mode with
  | .matchingVertex => decide (g=q)
  | .stutteringNeighbour => stutteringEdge e g q

theorem flagged_survey_probe_reports_on {C n m b w width N : ℕ} (L : FlaggedSurveyLayout C)
    (geom : OracleWalkGeometry L.scan.walk n m b w width) (d : Fin n→Fin m→Fin n) (x : Fin N→Bool) (hx : DensePrefix x w d)
    (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L.scan.walk n m b w width (.finish g g) ws)
    (hTarget : value (column L.target ws)=q.val)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let cap := origin+1+C*width
    let debit := 4*(C*width)+3
    let bit := surveyProbeTest L.mode (ordinalEdge d) g q
    ∃ (u v : ℕ→Symbol) (out : List (Row C)) (f : Fin 2),
      Block.Report (L.block 6) x cap origin t f origin u debit ∧
      (match L.mode with
      | .matchingVertex => v=u
      | .stutteringNeighbour =>
        Block.Report (L.block 7) x cap origin u 0 (origin+1) v
          (surveyRoundMoveDebit L.scan.walk n m b w width+1)) ∧
      Block.Report (L.block 8) x cap origin v (flagLabel (!bit)) origin v debit ∧
      Rows v (origin+1) out ∧ out.length=width ∧
      v origin=marker ∧ v cap=marker ∧ WalkKeeps L.scan.walk ws out := by
  obtain ⟨u,pre,f,hCopy,hBank,hCandidate,hData,hLeft,hRight,hFrame⟩ :=
    survey_load_candidate L.scan.walk geom x L.target g q origin t ws bank hTarget hl hw hr
  cases hMode : L.mode with
  | matchingVertex =>
    have hEqual := survey_final_match_report L.scan.walk x g q origin u pre
      hBank hCandidate hLeft hData hRight
    have hBit : decide (g≠q)= !(surveyProbeTest L.mode (ordinalEdge (b:=b) d) g q) := by
      rw [hMode]
      by_cases h : g=q <;> simp [surveyProbeTest,h]
    rw [hBit,hMode] at hEqual
    exact ⟨u,u,pre,f,hCopy,rfl,hEqual,hData,hBank.length,hLeft,hRight,hFrame⟩
  | stutteringNeighbour =>
    obtain ⟨v,out,hM,hCmp,hD,hN,hL,hR,hKeep⟩ :=
      survey_round_probe_report_on L.scan.walk geom d x hx g q origin u pre hBank hCandidate hLeft hData hRight
    have hBit : surveyProbeTest L.mode (ordinalEdge (b:=b) d) g q=stutteringEdge (ordinalEdge d) g q := by
      rw [hMode]
      rfl
    refine ⟨u,v,out,f,hCopy,survey_aligned_block_report _ x _ _ _ _ _ hM,?_,hD,hN,hL,hR,hFrame.trans hKeep⟩
    simpa only [hBit] using hCmp

theorem flagged_survey_probe_reports {C n m b w width : ℕ} (L : FlaggedSurveyLayout C)
    (geom : OracleWalkGeometry L.scan.walk n m b w width) (d : Fin n→Fin m→Fin n)
    (g q : WalkV n m b) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (bank : WalkBank L.scan.walk n m b w width (.finish g g) ws)
    (hTarget : value (column L.target ws)=q.val)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.stateFits d
    let cap := origin+1+C*width
    let debit := 4*(C*width)+3
    let bit := surveyProbeTest L.mode (ordinalEdge d) g q
    ∃ (u v : ℕ→Symbol) (out : List (Row C)) (f : Fin 2),
      Block.Report (L.block 6) x cap origin t f origin u debit ∧
      (match L.mode with
      | .matchingVertex => v=u
      | .stutteringNeighbour =>
        Block.Report (L.block 7) x cap origin u 0 (origin+1) v
          (surveyRoundMoveDebit L.scan.walk n m b w width+1)) ∧
      Block.Report (L.block 8) x cap origin v (flagLabel (!bit)) origin v debit ∧
      Rows v (origin+1) out ∧ out.length=width ∧
      v origin=marker ∧ v cap=marker ∧ WalkKeeps L.scan.walk ws out :=
  flagged_survey_probe_reports_on L geom d (raw geom.stateFits d) (raw_dense_prefix geom.stateFits d)
    g q origin t ws bank hTarget hl hw hr

theorem flagged_survey_store_bit {C n : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin n→Bool) (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (old hit : Bool)
    (hOne : value (column L.scan.walk.edge.one ws)=1)
    (hOld : value (column L.flag ws)=(if old then 1 else 0))
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*ws.length)=marker) :
    let cap := origin+1+C*ws.length
    ∃ u out,
      (if hit then ∃ f, Block.Report (L.block 9) x cap origin t f origin u (4*(C*ws.length)+3) else u=t) ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      value (column L.flag out)=(if old || hit then 1 else 0) ∧
      (∀ k,k≠L.flag→column k out=column k ws) ∧ u origin=marker ∧ u cap=marker := by
  cases hit with
  | false => exact ⟨t,ws,rfl,hw,rfl,by simpa using hOld,fun _ _ => rfl,hl,hr⟩
  | true =>
    obtain ⟨u,out,f,hRep,hData,hLen,hV,hKeep,hL,hEnd⟩ :=
      survey_set_hit_report L.scan.walk.edge.one L.flag x origin t ws hOne hl hw hr
    exact ⟨u,out,⟨f,hRep⟩,hData,hLen,by simpa using hV,hKeep,hL,hEnd⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
