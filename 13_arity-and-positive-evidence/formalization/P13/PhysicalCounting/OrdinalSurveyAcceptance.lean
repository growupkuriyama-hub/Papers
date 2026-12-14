import P13.PhysicalCounting.OrdinalSurveyTransfer

/-! The compositional boundary law for both deterministic and
nondeterministic survey commands. A command's first exit and the
dispatcher's single flag-dependent transfer are the only ways
an accepting survey branch can proceed. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.CommandLoop

def SurveyContinues {C n : ℕ} (L : OrdinalSurveyLayout C) (x : Fin n→Bool) (cap : ℕ) :
    Result 8 L.control n→Prop
  | .accept => True
  | .reject => False
  | .regular p cfg => AcceptRun (ordinalSurveyDriver L) x cap p cfg

theorem survey_call_continue {C n : ℕ} (L : OrdinalSurveyLayout C)
    (x : Fin n→Bool) (cap : ℕ) (p : Fin 8) (s : Config L.control n)
    (r : Result 8 L.control n) (cost : ℕ)
    (h : Call (ordinalSurveyDriver L) x cap p s r cost)
    (hCont : SurveyContinues L x cap r) :
    AcceptRun (ordinalSurveyDriver L) x cap p s := by
  obtain ⟨v,as,a,hE,hB,hR,_⟩ := h
  cases r with
  | accept => exact .final hE hB hR
  | reject => exact hCont.elim
  | regular q u => exact .next hE hB hR hCont

private theorem pad_before_accept_inverse {q Q c n : ℕ} (h : q≤Q) (M : Source q c) (x : Fin n→Bool)
    (e : Fin q→Bool) (s : Config q n) (w : List (Fin c))
    (hat : BeforeExit (pad h M) x (padExit e) (mapConfig (Fin.castLE h) s) w none) :
    BeforeExit M x e s w none := by
  induction w generalizing s with
  | nil =>
    rcases s with _|(_|⟨_,_,_,_⟩)
    · exact .nil _
    · cases hat
    · cases hat
  | cons a w ih =>
    cases hat with
    | cons hn hb =>
      rw [pad_step] at hb
      exact .cons (by simpa only [pad_atExit] using hn) (ih _ hb)

theorem survey_accept_first_command {C n : ℕ} (L : OrdinalSurveyLayout C)
    (x : Fin n→Bool) (p : Fin 8) (b cap : ℕ) (t : ℕ→Symbol)
    (hNo : ∀ as, BeforeExit (L.block p).source x (L.block p).exit
      (blockAt (L.block p).source b t) as none → False) :
    AcceptRun (ordinalSurveyDriver L) x cap p (ordinalSurveyAt L p b t) ↔
    ∃ (v : Config (L.block p).controls n) (as : List (Fin 2)) (a : Fin 2),
      FirstExit (L.block p).source x (L.block p).exit (blockAt (L.block p).source b t) as v ∧
      BoundedTrace (L.block p).source x cap (blockAt (L.block p).source b t) as ∧
      SurveyContinues L x cap
        (resume (ordinalSurveyDriver L) x p (mapConfig (Fin.castLE (L.block_fits p)) v) a) := by
  let D := ordinalSurveyDriver L
  let B := L.block p
  let f := L.block_fits p
  let S := blockAt (n:=n) B.source b t
  have hExit : D.exit p=padExit B.exit := by
    funext q
    exact pad_returned_isSome _ q
  constructor
  · intro h
    cases h with
    | direct hPre hBound =>
      rw [hExit] at hPre
      exact (hNo _ (pad_before_accept_inverse f B.source x B.exit S _ hPre)).elim
    | final hFirst hBound hResume =>
      rw [hExit] at hFirst
      obtain ⟨v,rfl,hE⟩ := pad_first_inverse f B.source x B.exit S _ _ hFirst
      exact ⟨v,_,_,hE,(pad_bounded_iff f B.source x S _).mp hBound,by rw [hResume]; trivial⟩
    | next hFirst hBound hResume hCont =>
      rw [hExit] at hFirst
      obtain ⟨v,rfl,hE⟩ := pad_first_inverse f B.source x B.exit S _ _ hFirst
      exact ⟨v,_,_,hE,(pad_bounded_iff f B.source x S _).mp hBound,by rw [hResume]; exact hCont⟩
  · rintro ⟨v,as,a,hE,hB,hCont⟩
    have hF : FirstExit (D.cmd p) x (D.exit p) (ordinalSurveyAt L p b t) as
        (mapConfig (Fin.castLE f) v) := by
      rw [hExit]
      exact pad_first f B.source x B.exit hE
    exact survey_call_continue L x cap p _ _ _ ⟨_,as,a,hF,
      (pad_bounded_iff f B.source x S as).mpr hB,rfl,rfl⟩ hCont

theorem survey_accept_deterministic_report {C n : ℕ} (L : OrdinalSurveyLayout C)
    (x : Fin n→Bool) (p : Fin 8) (b cap K : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (hRep : Block.Report (L.block p) x cap b t f b u K)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d) :
    AcceptRun (ordinalSurveyDriver L) x cap p (ordinalSurveyAt L p b t) ↔
      ∃ a, SurveyContinues L x cap (surveyReportedResult L p f a b u) := by
  obtain ⟨pc,w,hF,hBound,hFlag,_⟩ := hRep
  have hNo (as : List (Fin 2)) (h : BeforeExit (L.block p).source x (L.block p).exit
      (blockAt (L.block p).source b t) as none) : False :=
    hF.before_not_accepted hBlind h rfl
  rw [survey_accept_first_command L x p b cap t hNo]
  constructor
  · rintro ⟨v,as,a,hActual,_,hCont⟩
    rw [hActual.same_result hBlind hF,survey_resume_report L p pc f a b u x hFlag] at hCont
    exact ⟨a,hCont⟩
  · rintro ⟨a,hCont⟩
    exact ⟨_,w,a,hF,hBound,by rwa [survey_resume_report L p pc f a b u x hFlag]⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
