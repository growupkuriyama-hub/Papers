import P13.PhysicalCounting.PendingContinuation
import P13.PhysicalCounting.FlaggedSurveyHitTransfer

/-! Observe the actual final bank when composing the flagged ordinal
scan. In nonfinal sites the boundary law preserves the same selected
return configuration; at the final comparison it exposes the actual
unchanged payload tape and the restored marker head. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.CommandLoop

abbrev FlaggedPending {C n : ℕ} (L : FlaggedSurveyLayout C) (x : Fin n→Bool)
    (cap : ℕ) (last : Config (12*L.control) n) (p : Fin 12) (b : ℕ) (t : ℕ→Symbol) : Prop :=
  Pending (flaggedSurveyDriver L) x cap last p (flaggedSurveyAt L p b t)

theorem flagged_pending_site_iff {C n : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin n→Bool) (p : Fin 12) (b cap : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (last : Config (12*L.control) n) (localPC : Fin (L.block p).controls) (as : List (Fin 2))
    (hE : FirstExit (L.block p).source x (L.block p).exit (blockAt (L.block p).source b t)
      as (alignedAt localPC 0 (flaggedExitHead p b) u))
    (hB : BoundedTrace (L.block p).source x cap (blockAt (L.block p).source b t) as)
    (hRet : (L.block p).returned localPC=some f)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d) :
    FlaggedPending L x cap last p b t ↔
      ∃ a, ContinuePending (flaggedSurveyDriver L) x cap last p
          (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt localPC 0 (flaggedExitHead p b) u))
          (flaggedReportedResult L p f a b u) := by
  have h := pending_deterministic_block_exit L.block L.block_fits 0 p (flaggedSurveyBranch L.mode)
    x cap _ _ as last hE hB hBlind
  change FlaggedPending L x cap last p b t ↔
    ∃ a, ContinuePending (flaggedSurveyDriver L) x cap last p
      (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt localPC 0 (flaggedExitHead p b) u))
      (resume (flaggedSurveyDriver L) x p (mapConfig (Fin.castLE (L.block_fits p))
        (alignedAt localPC 0 (flaggedExitHead p b) u)) a) at h
  simpa only [flagged_resume_report L p localPC f _ b u x hRet] using h

theorem flagged_pending_next_iff {C n : ℕ} (L : FlaggedSurveyLayout C)
    (x : Fin n→Bool) (p q : Fin 12) (b cap cost : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (last : Config (12*L.control) n)
    (hRep : Block.Report (L.block p) x cap b t f (flaggedExitHead p b) u cost)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d)
    (hNext : ∀ a, flaggedReportedResult (n:=n) L p f a b u=.regular q (flaggedSurveyAt L q b u)) :
    FlaggedPending L x cap last p b t ↔ FlaggedPending L x cap last q b u := by
  obtain ⟨pc,as,hE,hB,hRet,_⟩ := hRep
  rw [flagged_pending_site_iff L x p b cap t u f last pc as hE hB hRet hBlind]
  simp only [hNext,ContinuePending]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
