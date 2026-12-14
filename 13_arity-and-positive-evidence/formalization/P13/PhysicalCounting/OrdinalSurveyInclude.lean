import P13.PhysicalCounting.OrdinalSurveyAcceptance

/-! Semantic interfaces for the nontrivial inclusion branch of
the survey. The predecessor preservation is applied to the actual
returned tape, not to a reconstructed bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph.Stream
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

theorem survey_deterministic_next_iff {C n : ℕ} (L : OrdinalSurveyLayout C)
    (x : Fin n→Bool) (p q : Fin 8) (b cap K : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (hRep : Block.Report (L.block p) x cap b t f b u K)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d)
    (hStep : ∀ a,ordinalSurveyDecision p f a=some (.inl q)) :
    AcceptRun (ordinalSurveyDriver L) x cap p (ordinalSurveyAt L p b t) ↔
      AcceptRun (ordinalSurveyDriver L) x cap q (ordinalSurveyAt L q b u) := by
  rw [survey_accept_deterministic_report L x p b cap K t u f hRep hBlind]
  simp only [surveyReportedResult,hStep,SurveyContinues]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

theorem survey_seed_continuation {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (geom : OrdinalSurveyGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (g p : WalkV n m b) (fuel : ℕ)
    (hLen : ws.length=width) (hFixed : L.walk.fixedBank n m b w ws)
    (hSrc : value (column L.source ws)=p.val) (hGoal : value (column L.remaining ws)=g.val)
    (hFuel : value (column L.depth ws)=fuel)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let D := ordinalSurveyDriver L
    let x := raw geom.walk.stateFits d
    let cap := origin+1+C*width
    ∃ u zs, WalkBank L.walk n m b w width (.count g p fuel) zs ∧
      Rows u (origin+1) zs ∧ u origin=marker ∧ u cap=marker ∧
      (∀ k∈L.caller,column k zs=column k ws) ∧
      (AcceptRun D x cap 2 (ordinalSurveyAt L 2 origin t) ↔
        AcceptRun D x cap 5 (ordinalSurveyAt L 5 origin u)) := by
  let x := raw geom.walk.stateFits d
  obtain ⟨t₁,t₂,u,f₁,f₂,f₃,hA,hB,hC,hRows,hLeft,hRight⟩ :=
    survey_seed_reports L x origin t ws hl hw (by rwa [hLen])
  rw [hLen] at hA hB hC hRight
  have h₁ := survey_deterministic_next_iff L x 2 3 origin _ _ t t₁ f₁ hA (arithmetic_blind _ x) (fun _ => rfl)
  have h₂ := survey_deterministic_next_iff L x 3 4 origin _ _ t₁ t₂ f₂ hB (arithmetic_blind _ x) (fun _ => rfl)
  have h₃ := survey_deterministic_next_iff L x 4 5 origin _ _ t₂ u f₃ hC (arithmetic_blind _ x) (fun _ => rfl)
  obtain ⟨hBank,hFrame⟩ := seed_copies_bank L geom ws g p fuel hLen hFixed hSrc hGoal hFuel
  exact ⟨u,_,hBank,hRows,hLeft,hRight,hFrame,h₁.trans (h₂.trans h₃)⟩

/-- If the continuation at the count increment depends only on the
outer columns, it is independent of which successful path writes
the walk's scratch. A path exists exactly when the survey can
include the ordinal in a continuing branch. -/
theorem survey_include_walk_iff {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (geom : OrdinalSurveyGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (g p : WalkV n m b) (fuel : ℕ)
    (bank : WalkBank L.walk n m b w width (.count g p fuel) ws)
    (hl : t origin=marker) (hRows : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker)
    (P : Prop)
    (hNext : ∀ u zs, WalkBank L.walk n m b w width (.finish g g) zs →
      Rows u (origin+1) zs → u origin=marker → u (origin+1+C*width)=marker →
      (∀ k∈L.caller,column k zs=column k ws) →
      (AcceptRun (ordinalSurveyDriver L) (raw geom.walk.stateFits d) (origin+1+C*width)
        6 (ordinalSurveyAt L 6 origin u) ↔ P)) :
    AcceptRun (ordinalSurveyDriver L) (raw geom.walk.stateFits d) (origin+1+C*width)
      5 (ordinalSurveyAt L 5 origin t) ↔ Walk (adjacencyStep (ordinalEdge d)) g fuel p ∧ P := by
  let x := raw geom.walk.stateFits d
  let cap := origin+1+C*width
  let D := ordinalSurveyDriver L
  have hKeep {zs : List (Row C)} (h : WalkKeeps L.walk ws zs) :
      ∀ k∈L.caller,column k zs=column k ws :=
    fun k hk => h k (geom.callerSafe k hk).1 (geom.callerSafe k hk).2.1
  have hFlag : (L.block 5).returned AcceptReturn.returnPC=some 1 := by
    change (if AcceptReturn.exit AcceptReturn.returnPC then some (1 : Fin 2) else none)=some 1
    simp [AcceptReturn.exit,AcceptReturn.returnPC,rightPC]
  constructor
  · intro h
    obtain ⟨v,as,a,hE,hB,hCont⟩ := (survey_accept_first_command L x 5 origin cap t
      (survey_walk_block_no_direct L.walk x origin t)).mp h
    obtain ⟨hWalk,u,zs,rfl,hBank,hLeft,hData,hEnd,hFrame⟩ :=
      survey_walk_block_sound L.walk origin geom.walk d g p fuel t ws bank hl hRows hr v as hE hB
    rw [survey_resume_report L 5 AcceptReturn.returnPC 1 a origin u x hFlag] at hCont
    change AcceptRun D x cap 6 (ordinalSurveyAt L 6 origin u) at hCont
    exact ⟨hWalk,(hNext u zs hBank hData hLeft hEnd (hKeep hFrame)).mp hCont⟩
  · rintro ⟨hWalk,hP⟩
    obtain ⟨u,zs,hRep,hBank,hLeft,hData,hEnd,hFrame⟩ :=
      survey_walk_block_report L.walk origin geom.walk d g p fuel t ws bank hl hRows hr hWalk
    obtain ⟨cost,_,hCall⟩ := survey_report_makes_call L 5 x origin cap _ t u 1 0 hRep
    have hCont := (hNext u zs hBank hData hLeft hEnd (hKeep hFrame)).mpr hP
    exact survey_call_continue L x cap 5 _ _ cost hCall hCont

end P13.Diagnostics.Indexed.PhysicalAdapter
