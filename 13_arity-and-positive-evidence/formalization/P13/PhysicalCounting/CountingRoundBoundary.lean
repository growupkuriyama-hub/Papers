import P13.PhysicalCounting.CountingRoundReset

/-! The outer round consumes the exact report of each local bank
command, transfers the work head by one cell, and keeps the same
observed eventual return throughout the round. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.CommandLoop

def countingRoundAt {C n : ℕ} (L : CountingRoundLayout C) (p : Fin 8)
    (b : ℕ) (t : ℕ→Symbol) : Config L.control n :=
  blockAt ((countingRoundDriver L).cmd p) b t

def roundReportedResult {C n : ℕ} (L : CountingRoundLayout C) (p : Fin 8) (f : Fin 2)
    (b : ℕ) (t : ℕ→Symbol) : Result 8 L.control n :=
  match countingRoundDecision p f with
  | some (.inl q) => .regular q (countingRoundAt L q b t)
  | some (.inr _) => .accept
  | none => .reject

theorem round_resume_report {C n : ℕ} (L : CountingRoundLayout C) (p : Fin 8)
    (localPC : Fin (L.block p).controls) (f a : Fin 2) (b : ℕ) (t : ℕ→Symbol)
    (x : Fin n→Bool) (hRet : (L.block p).returned localPC=some f) :
    resume (countingRoundDriver L) x p
      (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt localPC 0 b t)) a=
      roundReportedResult L p f b t := by
  have h : (countingRoundDriver L).returned p (localPC.castLE (L.block_fits p))=some f := by
    change padReturned (L.block p).returned (localPC.castLE (L.block_fits p))=some f
    rwa [pad_returned]
  have hh : (countingRoundDriver L).branch=countingRoundBranch := rfl
  simp only [resume,mapConfig,alignedAt,h,hh,countingRoundBranch,roundReportedResult]
  rcases countingRoundDecision p f with _|(_|_) <;>
    simp [move,moveNat,countingRoundAt,blockAt,alignedAt]

abbrev RoundPending {C n : ℕ} (L : CountingRoundLayout C) (x : Fin n→Bool)
    (cap : ℕ) (last : Config (8*L.control) n) (p : Fin 8) (b : ℕ) (t : ℕ→Symbol) : Prop :=
  Pending (countingRoundDriver L) x cap last p (countingRoundAt L p b t)

theorem round_pending_site_iff {C n : ℕ} (L : CountingRoundLayout C)
    (x : Fin n→Bool) (p : Fin 8) (b cap : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (last : Config (8*L.control) n) (localPC : Fin (L.block p).controls) (as : List (Fin 2))
    (hE : FirstExit (L.block p).source x (L.block p).exit (blockAt (L.block p).source b t)
      as (alignedAt localPC 0 b u))
    (hB : BoundedTrace (L.block p).source x cap (blockAt (L.block p).source b t) as)
    (hRet : (L.block p).returned localPC=some f)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d) :
    RoundPending L x cap last p b t ↔
      ContinuePending (countingRoundDriver L) x cap last p
        (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt localPC 0 b u))
        (roundReportedResult L p f b u) := by
  have h := pending_deterministic_block_exit L.block L.block_fits 0 p countingRoundBranch
    x cap _ _ as last hE hB hBlind
  change RoundPending L x cap last p b t ↔
    ∃ a, ContinuePending (countingRoundDriver L) x cap last p
      (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt localPC 0 b u))
      (resume (countingRoundDriver L) x p (mapConfig (Fin.castLE (L.block_fits p))
        (alignedAt localPC 0 b u)) a) at h
  simpa only [round_resume_report L p localPC f _ b u x hRet,exists_const] using h

theorem round_pending_next_iff {C n : ℕ} (L : CountingRoundLayout C)
    (x : Fin n→Bool) (p q : Fin 8) (b cap debit : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (last : Config (8*L.control) n) (hRep : Block.Report (L.block p) x cap b t f b u debit)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d)
    (hNext : roundReportedResult (n:=n) L p f b u=.regular q (countingRoundAt L q b u)) :
    RoundPending L x cap last p b t ↔ RoundPending L x cap last q b u := by
  obtain ⟨pc,as,hE,hB,hF,_⟩ := hRep
  rw [round_pending_site_iff L x p b cap t u f last pc as hE hB hF hBlind,hNext]
  rfl

end P13.Diagnostics.Indexed.PhysicalAdapter
