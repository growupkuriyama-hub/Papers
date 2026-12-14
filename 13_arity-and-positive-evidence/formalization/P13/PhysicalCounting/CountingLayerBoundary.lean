import P13.PhysicalCounting.CountingLayerFinal

/-! Actual continuation semantics of the layer dispatcher. For a
deterministic register operation only its exact first exit can
continue. Nested callbacks cannot halt the enclosing machine. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.CommandLoop

abbrev LayerAccept {C n : ℕ} (L : CountingLayerLayout C) (x : Fin n→Bool)
    (cap : ℕ) (p : Fin 13) (b : ℕ) (t : ℕ→Symbol) : Prop :=
  AcceptRun (countingLayerDriver L) x cap p (countingLayerAt L p b t)

def layerReportedResult {C n : ℕ} (L : CountingLayerLayout C) (p : Fin 13) (f : Fin 2)
    (b : ℕ) (t : ℕ→Symbol) : Result 13 L.control n :=
  match countingLayerDecision p f with
  | some (.inl q) => .regular q (countingLayerAt L q b t)
  | some (.inr _) => .accept
  | none => .reject

theorem layer_resume_report {C n : ℕ} (L : CountingLayerLayout C) (p : Fin 13)
    (localPC : Fin (L.block p).controls) (f a : Fin 2) (b : ℕ) (t : ℕ→Symbol)
    (x : Fin n→Bool) (hRet : (L.block p).returned localPC=some f) :
    resume (countingLayerDriver L) x p
      (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt localPC 0 b t)) a=
      layerReportedResult L p f b t := by
  have h : (countingLayerDriver L).returned p (localPC.castLE (L.block_fits p))=some f := by
    change padReturned (L.block p).returned (localPC.castLE (L.block_fits p))=some f
    rwa [pad_returned]
  have hh : (countingLayerDriver L).branch=countingLayerBranch := rfl
  simp only [resume,mapConfig,alignedAt,h,hh,countingLayerBranch,layerReportedResult]
  rcases countingLayerDecision p f with _|(_|_) <;>
    simp [move,moveNat,countingLayerAt,blockAt,alignedAt]

theorem layer_accept_site_iff {C n : ℕ} (L : CountingLayerLayout C)
    (x : Fin n→Bool) (p : Fin 13) (b cap : ℕ) (t u : ℕ→Symbol) (f : Fin 2) (debit : ℕ)
    (hRep : Block.Report (L.block p) x cap b t f b u debit)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d) :
    LayerAccept L x cap p b t ↔ ContinueCall (countingLayerDriver L) x cap (layerReportedResult L p f b u) := by
  obtain ⟨localPC,as,hE,hB,hRet,_⟩ := hRep
  have h := accept_deterministic_block_exit L.block L.block_fits 0 p countingLayerBranch
    x cap _ _ as hE hB hBlind
  change LayerAccept L x cap p b t ↔
    ∃ a, ContinueCall (countingLayerDriver L) x cap
      (resume (countingLayerDriver L) x p
        (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt localPC 0 b u)) a) at h
  simpa only [layer_resume_report L p localPC f _ b u x hRet,exists_const] using h

theorem layer_accept_next_iff {C n : ℕ} (L : CountingLayerLayout C)
    (x : Fin n→Bool) (p q : Fin 13) (b cap debit : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (hRep : Block.Report (L.block p) x cap b t f b u debit)
    (hBlind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d)
    (hNext : layerReportedResult (n:=n) L p f b u=.regular q (countingLayerAt L q b u)) :
    LayerAccept L x cap p b t ↔ LayerAccept L x cap q b u := by
  rw [layer_accept_site_iff L x p b cap t u f debit hRep hBlind,hNext]
  rfl

theorem layer_accept_callback_iff {C n : ℕ} (L : CountingLayerLayout C)
    (x : Fin n→Bool) (p : Fin 13) (b cap : ℕ) (t : ℕ→Symbol)
    (hNo : ∀ as, BeforeExit (L.block p).source x (L.block p).exit (blockAt (L.block p).source b t) as none → False) :
    LayerAccept L x cap p b t ↔
      ∃ (v : Config (L.block p).controls n) (as : List (Fin 2)) (a : Fin 2),
        FirstExit (L.block p).source x (L.block p).exit (blockAt (L.block p).source b t) as v ∧
        BoundedTrace (L.block p).source x cap (blockAt (L.block p).source b t) as ∧
        ContinueCall (countingLayerDriver L) x cap (resume (countingLayerDriver L) x p
          (mapConfig (Fin.castLE (L.block_fits p)) v) a) :=
  accept_block_after_first_exit L.block L.block_fits 0 p countingLayerBranch x cap _ hNo

theorem layer_callback_report_continue {C n : ℕ} (L : CountingLayerLayout C)
    (x : Fin n→Bool) (p : Fin 13) (b cap debit : ℕ) (t u : ℕ→Symbol) (f : Fin 2)
    (hRep : Block.Report (L.block p) x cap b t f b u debit)
    (hC : ContinueCall (countingLayerDriver L) x cap (layerReportedResult L p f b u)) :
    LayerAccept L x cap p b t := by
  obtain ⟨localPC,as,hE,hB,hRet,_⟩ := hRep
  obtain ⟨hF,hBound⟩ := (padded_block_returns L.block L.block_fits 0 p countingLayerBranch x
    (blockAt (L.block p).source b t) (alignedAt localPC 0 b u) as).mpr ⟨hE,hB⟩
  refine continue_after_call (countingLayerDriver L) x cap p _ _ _ ⟨_,as,0,hF,hBound,?_,rfl⟩ hC
  exact layer_resume_report L p localPC f 0 b u x hRet

theorem returning_before_no_accept {q n : ℕ} (M : Source q 2) (x : Fin n→Bool)
    (exit : Fin (q+1)→Bool) (s : Config (q+1) n) (hs : s≠none) (as : List (Fin 2))
    (h : BeforeExit (AcceptReturn.program M) x exit s as none) : False := by
  have hRun := h.replay
  have hNever (t : Config (q+1) n) (ht : t≠none) :
      read (TwoTrack.step (AcceptReturn.program M) x) t as≠none := by
    clear h hRun
    induction as generalizing t with
    | nil => exact ht
    | cons a as ih => exact ih _ (returning_never_halts_directly _ x t a ht)
  exact hNever s hs hRun

end P13.Diagnostics.Indexed.PhysicalAdapter
