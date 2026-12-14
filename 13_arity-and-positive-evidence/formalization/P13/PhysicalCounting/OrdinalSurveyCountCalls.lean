import P13.PhysicalCounting.OrdinalSurveyCountBank

/-! Inversion of the four non-walk sites used in the outer
count recurrence: test the index, choose skip/include, increment
only on an included vertex, and compare the final cardinality. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

abbrev SurveyAt {C n : ℕ} (L : OrdinalSurveyLayout C) (x : Fin n→Bool) (cap : ℕ)
    (p : Fin 8) (b : ℕ) (t : ℕ→Symbol) : Prop :=
  AcceptRun (ordinalSurveyDriver L) x cap p (ordinalSurveyAt L p b t)

theorem survey_count_guard {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : SurveyCountGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source : WalkV n m b) (depth expected rem cnt : ℕ)
    (bank : SurveyCountBank L w width source depth expected rem cnt ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.base.walk.stateFits d
    let cap := origin+1+C*width
    SurveyAt L x cap 0 origin t ↔ SurveyAt L x cap (if rem=0 then 7 else 1) origin t := by
  let x := raw geom.base.walk.stateFits d
  have hZero := bank.fixed (L.walk.edge.zero,0) (by simp [OracleWalkLayout.constants])
  have hRep := compare_report L.walk.edge.zero L.remaining x origin t ws hl hRows
    (by rwa [bank.widthReady]) le_rfl
  rw [bank.widthReady,hZero,bank.remainingReady] at hRep
  apply survey_deterministic_next_iff L x 0 _ origin _ _ t t _ hRep (compare_block_blind _ _ x)
  intro a
  by_cases he : rem=0
  · simp [he,flagLabel,ordinalSurveyDecision]
  · simp [he,Ne.symm he,flagLabel,ordinalSurveyDecision]

theorem survey_count_compare {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : SurveyCountGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source : WalkV n m b) (depth expected rem cnt : ℕ)
    (bank : SurveyCountBank L w width source depth expected rem cnt ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.base.walk.stateFits d
    SurveyAt L x (origin+1+C*width) 7 origin t ↔ cnt=expected := by
  let x := raw geom.base.walk.stateFits d
  have hRep := compare_report L.expected L.count x origin t ws hl hRows (by rwa [bank.widthReady]) le_rfl
  rw [bank.widthReady,bank.expectedReady,bank.countReady] at hRep
  dsimp only [SurveyAt]
  rw [survey_accept_deterministic_report L x 7 _ _ _ t t _ hRep (compare_block_blind _ _ x)]
  by_cases he : cnt=expected
  · simp [he,flagLabel,ordinalSurveyDecision,surveyReportedResult,SurveyContinues]
  · simp [he,Ne.symm he,flagLabel,ordinalSurveyDecision,surveyReportedResult,SurveyContinues]

theorem survey_count_decrement {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : SurveyCountGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source : WalkV n m b) (depth expected rem cnt : ℕ)
    (bank : SurveyCountBank L w width source depth expected (rem+1) cnt ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, SurveyCountBank L w width source depth expected rem cnt zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      (SurveyAt L x cap 1 origin t ↔ SurveyAt L x cap 0 origin u ∨ SurveyAt L x cap 2 origin u) := by
  let x := raw geom.base.walk.stateFits d
  have hZero := bank.fixed (L.walk.edge.zero,0) (by simp [OracleWalkLayout.constants])
  obtain ⟨u,zs,hRep,hData,hLen,hDec,hKeep,hLeft,hRight⟩ :=
    survey_decrement_report L.walk.edge.zero L.remaining x origin t ws hZero
      (by rw [bank.remainingReady]; omega) hl hRows (by rwa [bank.widthReady])
  have bank' := bank.decrement geom hLen hDec hKeep
  rw [bank.widthReady] at hRep hRight
  refine ⟨u,zs,bank',hData,hLeft,hRight,?_⟩
  dsimp only [SurveyAt]
  rw [survey_accept_deterministic_report L x 1 _ _ _ t u 0 hRep (arithmetic_blind _ x)]
  constructor
  · rintro ⟨a,ha⟩
    fin_cases a
    · exact .inl ha
    · exact .inr ha
  · rintro (hs|hi)
    · exact ⟨0,hs⟩
    · exact ⟨1,hi⟩

theorem survey_count_increment {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (d : Fin n→Fin m→Fin n) (geom : SurveyCountGeometry L n m b w width)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (source : WalkV n m b) (depth expected rem cnt : ℕ)
    (bank : SurveyCountBank L w width source depth expected rem cnt ws)
    (hCap : rem+cnt+1≤P11.FixedTyping.LabelledGraph.Stream.Config.vertexWidth n m b)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let x := raw geom.base.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, SurveyCountBank L w width source depth expected rem (cnt+1) zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      (SurveyAt L x cap 6 origin t ↔ SurveyAt L x cap 0 origin u) := by
  let x := raw geom.base.walk.stateFits d
  have hZero := bank.fixed (L.walk.edge.zero,0) (by simp [OracleWalkLayout.constants])
  have hFit : value (column L.count ws)+1<2^ws.length := by
    rw [bank.countReady,bank.widthReady]
    have := geom.base.capacity
    omega
  obtain ⟨u,zs,hRep,hData,hLen,hInc,hKeep,hLeft,hRight⟩ :=
    survey_increment_report L.walk.edge.zero L.count x origin t ws hZero hFit hl hRows
      (by rwa [bank.widthReady])
  have bank' := bank.increment geom hCap hLen hInc hKeep
  rw [bank.widthReady] at hRep hRight
  exact ⟨u,zs,bank',hData,hLeft,hRight,survey_deterministic_next_iff L x 6 0 origin _ _ t u 0
    hRep (arithmetic_blind _ x) (fun _ => rfl)⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
