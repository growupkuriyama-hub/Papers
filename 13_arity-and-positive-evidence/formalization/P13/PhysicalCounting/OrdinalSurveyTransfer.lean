import P13.PhysicalCounting.OrdinalSurveySeed

/-! No three-head or bulk-copy step is assumed at a survey
handoff: the dispatcher moves the work head right once and
selects the next local command on the actual bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def surveyReportedResult {C n : ℕ} (L : OrdinalSurveyLayout C) (p : Fin 8) (f a : Fin 2)
    (b : ℕ) (t : ℕ→Symbol) : Result 8 L.control n :=
  match ordinalSurveyDecision p f a with
  | some (.inl q) => .regular q (ordinalSurveyAt L q b t)
  | some (.inr _) => .accept
  | none => .reject

theorem survey_resume_report {C n : ℕ} (L : OrdinalSurveyLayout C) (p : Fin 8)
    (localPC : Fin (L.block p).controls) (f a : Fin 2) (b : ℕ) (t : ℕ→Symbol)
    (x : Fin n→Bool) (hRet : (L.block p).returned localPC=some f) :
    resume (ordinalSurveyDriver L) x p
      (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt localPC 0 b t)) a=
      surveyReportedResult L p f a b t := by
  have h : (ordinalSurveyDriver L).returned p (localPC.castLE (L.block_fits p))=some f := by
    change padReturned (L.block p).returned (localPC.castLE (L.block_fits p))=some f
    rwa [pad_returned]
  have hh : (ordinalSurveyDriver L).branch=ordinalSurveyBranch := rfl
  simp only [resume,mapConfig,alignedAt,h,hh,ordinalSurveyBranch,surveyReportedResult]
  rcases ordinalSurveyDecision p f a with _|(_|_) <;>
    simp [move,moveNat,ordinalSurveyAt,blockAt,alignedAt]

theorem survey_report_makes_call {C n : ℕ} (L : OrdinalSurveyLayout C) (p : Fin 8)
    (x : Fin n→Bool) (b cap K : ℕ) (t u : ℕ→Symbol) (f a : Fin 2)
    (hRep : Block.Report (L.block p) x cap b t f b u K) :
    ∃ cost≤K, Call (ordinalSurveyDriver L) x cap p (ordinalSurveyAt L p b t)
        (surveyReportedResult L p f a b u) cost := by
  obtain ⟨localPC,w,hE,hB,hRet,hTime⟩ := hRep
  have hh := (padded_block_returns L.block L.block_fits 0 p ordinalSurveyBranch x
    (blockAt (L.block p).source b t) (alignedAt localPC 0 b u) w).mpr ⟨hE,hB⟩
  exact ⟨w.length+1,hTime,_,w,a,hh.1,hh.2,survey_resume_report L p localPC f a b u x hRet,rfl⟩

/-- The three certified copies form consecutive calls of the real
survey, with the exact prepared walk bank at site five. -/
theorem survey_seed_makes_calls {C n m b w width : ℕ} (L : OrdinalSurveyLayout C)
    (geom : OrdinalSurveyGeometry L n m b w width) (d : Fin n→Fin m→Fin n)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row C)) (g p : WalkV n m b) (fuel : ℕ)
    (hLen : ws.length=width) (hFixed : L.walk.fixedBank n m b w ws)
    (hSrc : value (column L.source ws)=p.val) (hGoal : value (column L.remaining ws)=g.val)
    (hFuel : value (column L.depth ws)=fuel)
    (hl : t origin=marker) (hw : Rows t (origin+1) ws) (hr : t (origin+1+C*width)=marker) :
    let D := ordinalSurveyDriver L
    let x := raw geom.walk.stateFits d
    let cap := origin+1+C*width
    let K := 4*(C*width)+3
    ∃ (t₁ t₂ t₃ : ℕ→Symbol) (zs : List (Row C)) (c₁ c₂ c₃ : ℕ),
      c₁+c₂+c₃≤3*K ∧
      Call D x cap 2 (ordinalSurveyAt L 2 origin t) (.regular 3 (ordinalSurveyAt L 3 origin t₁)) c₁ ∧
      Call D x cap 3 (ordinalSurveyAt L 3 origin t₁) (.regular 4 (ordinalSurveyAt L 4 origin t₂)) c₂ ∧
      Call D x cap 4 (ordinalSurveyAt L 4 origin t₂) (.regular 5 (ordinalSurveyAt L 5 origin t₃)) c₃ ∧
      WalkBank L.walk n m b w width (.count g p fuel) zs ∧
      Rows t₃ (origin+1) zs ∧ t₃ origin=marker ∧ t₃ (origin+1+C*width)=marker ∧
      (∀ k∈L.caller,column k zs=column k ws) := by
  let x := raw geom.walk.stateFits d
  obtain ⟨t₁,t₂,t₃,f₁,f₂,f₃,hA,hB,hC,hRows,hLeft,hRight⟩ :=
    survey_seed_reports L x origin t ws hl hw (by rwa [hLen])
  rw [hLen] at hA hB hC hRight
  obtain ⟨c₁,hT₁,h₁⟩ := survey_report_makes_call L 2 x origin _ _ t t₁ f₁ 0 hA
  obtain ⟨c₂,hT₂,h₂⟩ := survey_report_makes_call L 3 x origin _ _ t₁ t₂ f₂ 0 hB
  obtain ⟨c₃,hT₃,h₃⟩ := survey_report_makes_call L 4 x origin _ _ t₂ t₃ f₃ 0 hC
  obtain ⟨hBank,hFrame⟩ := seed_copies_bank L geom ws g p fuel hLen hFixed hSrc hGoal hFuel
  exact ⟨t₁,t₂,t₃,_,c₁,c₂,c₃,by omega,h₁,h₂,h₃,hBank,hRows,hLeft,hRight,hFrame⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
