import P13.PhysicalCounting.OracleWalkInvariant

/-! Reports at actual command boundaries. A live report contains
the first-exit trace, not just a proposed return configuration.
The central dispatcher then consumes its exact flag and position. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open TwoTrack.CommandLoop

def walkReportedResult {C n : ℕ} (L : OracleWalkLayout C) (p : Fin 4) (f : Fin 2)
    (j : ℕ) (u : ℕ→Symbol) : Result 4 L.control n :=
  if p=0 then
    .regular (if f=0 then 3 else 1) (oracleWalkAt L (if f=0 then 3 else 1) j u)
  else if p=1 then
    if f=1 then .regular 2 (alignedAt ((oracleWalkDriver L).cmd 2).initial 0 j u) else .reject
  else if p=2 then .regular 0 (alignedAt ((oracleWalkDriver L).cmd 0).initial 0 j u)
  else if f=0 then .accept else .reject

theorem walk_resume_report {C n : ℕ} (L : OracleWalkLayout C) (p : Fin 4)
    (pc : Fin (L.block p).controls) (f : Fin 2) (j : ℕ) (u : ℕ→Symbol)
    (h : (L.block p).returned pc=some f) (x : Fin n→Bool) (a : Fin 2) :
    CommandLoop.resume (oracleWalkDriver L) x p
      (mapConfig (Fin.castLE (L.block_fits p)) (alignedAt pc 0 j u)) a=walkReportedResult L p f j u := by
  have hr : (oracleWalkDriver L).returned p (pc.castLE (L.block_fits p))=some f := by
    change padReturned (L.block p).returned (pc.castLE (L.block_fits p))=some f
    rw [pad_returned,h]
  have hbranch : (oracleWalkDriver L).branch=oracleWalkBranch := rfl
  simp only [CommandLoop.resume,alignedAt,mapConfig,hr,hbranch]
  by_cases h0 : p=0
  · simp [alignedAt,oracleWalkBranch,walkReportedResult,h0,move,moveNat,oracleWalkAt,blockAt]
  · by_cases h1 : p=1
    · by_cases hf : f=1 <;> simp [alignedAt,oracleWalkBranch,walkReportedResult,h0,h1,hf,move,moveNat]
    · by_cases h2 : p=2
      · simp [alignedAt,oracleWalkBranch,walkReportedResult,h0,h1,h2,move,moveNat]
      · by_cases hf : f=0 <;> simp [alignedAt,oracleWalkBranch,walkReportedResult,h0,h1,h2,hf]

def Block.Report {n : ℕ} (B : Block 2 2) (x : Fin n→Bool) (cap b : ℕ) (t : ℕ→Symbol)
    (f : Fin 2) (j : ℕ) (u : ℕ→Symbol) (budget : ℕ) : Prop :=
  ∃ (pc : Fin B.controls) (w : List (Fin 2)), FirstExit B.source x B.exit (blockAt B.source b t) w (alignedAt pc 0 j u) ∧
    BoundedTrace B.source x cap (blockAt B.source b t) w ∧
    B.returned pc=some f ∧ w.length+1≤budget

theorem report_makes_call {C n : ℕ} (L : OracleWalkLayout C) (p : Fin 4) (x : Fin n→Bool)
    (cap b : ℕ) (t : ℕ→Symbol) (f : Fin 2) (j : ℕ) (u : ℕ→Symbol) (budget : ℕ)
    (h : Block.Report (L.block p) x cap b t f j u budget) :
    ∃ cost≤budget, Call (oracleWalkDriver L) x cap p (oracleWalkAt L p b t) (walkReportedResult L p f j u) cost := by
  obtain ⟨pc,w,hE,hB,hf,hT⟩ := h
  refine ⟨w.length+1,hT,?_⟩
  have hh := walk_call_pack L x p b t (alignedAt pc 0 j u) w 0 hE hB
  rwa [walk_resume_report L p pc f j u hf] at hh

theorem deterministic_report_call {C n : ℕ} (L : OracleWalkLayout C) (p : Fin 4) (x : Fin n→Bool)
    (cap b : ℕ) (t : ℕ→Symbol) (f : Fin 2) (j : ℕ) (u : ℕ→Symbol) (budget : ℕ)
    (h : Block.Report (L.block p) x cap b t f j u budget)
    (blind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d)
    {r : Result 4 L.control n} {cost : ℕ}
    (hCall : Call (oracleWalkDriver L) x cap p (oracleWalkAt L p b t) r cost) :
    r=walkReportedResult L p f j u := by
  obtain ⟨pc,w,hE,_,hf,_⟩ := h
  obtain ⟨v,vw,a,hActual,_,he⟩ := walk_call_unpack L x p b t r cost hCall
  have hv := hActual.same_result blind hE
  rw [hv,walk_resume_report L p pc f j u hf] at he
  exact he.symm

theorem deterministic_report_no_direct {C n : ℕ} (L : OracleWalkLayout C) (p : Fin 4) (x : Fin n→Bool)
    (cap b : ℕ) (t : ℕ→Symbol) (f : Fin 2) (j : ℕ) (u : ℕ→Symbol) (budget : ℕ)
    (h : Block.Report (L.block p) x cap b t f j u budget)
    (blind : ∀ s a d, TwoTrack.step (L.block p).source x s a=TwoTrack.step (L.block p).source x s d)
    (w : List (Fin 2)) (hBad : BeforeExit ((oracleWalkDriver L).cmd p) x ((oracleWalkDriver L).exit p)
      (oracleWalkAt L p b t) w none) : False := by
  obtain ⟨pc,as,hE,_,_,_⟩ := h
  exact hE.before_not_accepted blind (walk_before_unpack L x p b t w hBad) rfl

theorem compare_report {C n cap : ℕ} (a d : Fin C) (x : Fin n→Bool) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker)
    (hcap : b+1+C*ws.length≤cap) :
    Block.Report (compareBlock a d) x cap b t
      (flagLabel (decide (value (column a ws)≠value (column d ws)))) b t (4*(C*ws.length)+3) := by
  obtain ⟨w,hT,hE,hB⟩ := compare_block_trace a d x b t ws hl hw hr
  exact ⟨_,w,hE,hB.mono hcap,compare_block_returned a d _,by omega⟩

theorem tick_report {C n cap : ℕ} (L : OracleWalkLayout C) (x : Fin n→Bool) (b : ℕ)
    (t u : ℕ→Symbol) (cost : ℕ) (h : AlignedRun L.tick x 0 (b+1) cap cost t u) :
    Block.Report L.tickBlock x cap b t 0 (b+1) u (cost+1) := by
  obtain ⟨pc,w,hT,hB,hE⟩ := h.trace
  obtain ⟨he,hs⟩ := hE.singleChoice hB (0 : Fin 2)
  rw [←tick_block_exit L] at he
  have hf : L.tick.stop pc=true := hE.at_end
  refine ⟨pc,List.replicate w.length 0,he,hs,?_,by simpa using Nat.add_le_add_right hT 1⟩
  change (if L.tick.stop pc then some (0 : Fin 2) else none)=some 0
  simp only [hf,if_true]

end P13.Diagnostics.Indexed.PhysicalAdapter
