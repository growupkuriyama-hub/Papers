import P13.PhysicalCounting.FlaggedSurveyProbe
import P13.PhysicalCounting.BlockContinuation

/-! Inverting a deterministic flagged-survey command boundary. The
round probe is the only block whose work head already points to the
first payload cell; its handoff must not advance it again. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.CommandLoop

def flaggedSurveyAt {C n : ℕ} (L : FlaggedSurveyLayout C) (p : Fin 12) (b : ℕ) (t : ℕ→Symbol) :
    Config L.control n := blockAt ((flaggedSurveyDriver L).cmd p) b t

def flaggedExitHead (p : Fin 12) (b : ℕ) : ℕ :=
  if p=7 then b+1 else b

def flaggedReportedResult {C n : ℕ} (L : FlaggedSurveyLayout C) (p : Fin 12)
    (f a : Fin 2) (b : ℕ) (t : ℕ→Symbol) : Result 12 L.control n :=
  match flaggedSurveyBranch L.mode p f .leftEnd (t b) a with
  | .next q _ _ => .regular q (flaggedSurveyAt L q b t)
  | .accept => .accept
  | .reject => .reject

theorem flagged_resume_report {C n : ℕ} (L : FlaggedSurveyLayout C) (p : Fin 12)
    (localPC : Fin (L.block p).controls) (f a : Fin 2) (b : ℕ) (t : ℕ→Symbol)
    (x : Fin n→Bool) (hRet : (L.block p).returned localPC=some f) :
    resume (flaggedSurveyDriver L) x p (mapConfig (Fin.castLE (L.block_fits p))
      (alignedAt localPC 0 (flaggedExitHead p b) t)) a=flaggedReportedResult L p f a b t := by
  have h : (flaggedSurveyDriver L).returned p (localPC.castLE (L.block_fits p))=some f := by
    change padReturned (L.block p).returned (localPC.castLE (L.block_fits p))=some f
    rwa [pad_returned]
  have hh : (flaggedSurveyDriver L).branch=flaggedSurveyBranch L.mode := rfl
  simp only [resume,mapConfig,alignedAt,h,hh,flaggedReportedResult]
  fin_cases p <;> fin_cases f <;> fin_cases a <;> cases hMode : L.mode <;>
    simp [hMode,flaggedSurveyBranch,flaggedExitHead,flaggedSurveyAt,blockAt,alignedAt,move,moveNat]

theorem flagged_deterministic_site_iff {C n : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin n→Bool) (p : Fin 12) (b cap cost : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (hRep : Block.Report (L.block p) x cap b t f (flaggedExitHead p b) u cost)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d) :
    AcceptRun (flaggedSurveyDriver L) x cap p (flaggedSurveyAt L p b t) ↔
      ∃ a, ContinueCall (flaggedSurveyDriver L) x cap (flaggedReportedResult L p f a b u) := by
  obtain ⟨pc,as,hE,hB,hRet,_⟩ := hRep
  have h := accept_deterministic_block_exit L.block L.block_fits 0 p (flaggedSurveyBranch L.mode)
    x cap _ _ as hE hB hBlind
  change AcceptRun (flaggedSurveyDriver L) x cap p (flaggedSurveyAt L p b t) ↔
    ∃ a, ContinueCall (flaggedSurveyDriver L) x cap
      (resume (flaggedSurveyDriver L) x p (mapConfig (Fin.castLE (L.block_fits p))
        (alignedAt pc 0 (flaggedExitHead p b) u)) a) at h
  simpa only [flagged_resume_report L p pc f _ b u x hRet] using h

end P13.Diagnostics.Indexed.PhysicalAdapter
