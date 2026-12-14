import P13.PhysicalCounting.MeteredReturnCalls
import P13.PhysicalCounting.OracleWalkReports

/-! Charge each real padded block report in a nested returning
dispatcher. These lemmas let the next metering induction re-use
already verified local bank debits without re-running a subprogram. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack
open TwoTrack.CommandLoop

theorem metered_report_next {K Q n : ℕ} (B : Fin K→Block 2 2)
    (fits : ∀ p,(B p).controls≤Q) (entry p q : Fin K)
    (branch : Fin K→Fin 2→InputSymbol→Symbol→Fin 2→CommandLoop.Jump K)
    (x : Fin n→Bool) (b cap debit j rest : ℕ) (t u : ℕ→Symbol) (f a : Fin 2)
    (v : Config Q n) (last : Config (K*Q) n)
    (h : Block.Report (B p) x cap b t f j u debit)
    (hNext : ∀ localPC : Fin (B p).controls, (B p).returned localPC=some f →
      resume (blocks B fits entry branch) x p (mapConfig (Fin.castLE (fits p))
        (alignedAt localPC 0 j u)) a=.regular q v)
    (hTail : MeteredPending (blocks B fits entry branch) x cap last q v rest) :
    ∃ cost≤debit+rest, MeteredPending (blocks B fits entry branch) x cap last p
      (mapConfig (Fin.castLE (fits p)) (blockAt (B p).source b t)) cost := by
  obtain ⟨localPC,as,hE,hB,hF,hT⟩ := h
  obtain ⟨hE',hB'⟩ := (padded_block_returns B fits entry p branch x
    (blockAt (B p).source b t) (alignedAt localPC 0 j u) as).mpr ⟨hE,hB⟩
  exact ⟨as.length+1+rest,by omega,.next hE' hB' (hNext localPC hF) hTail⟩

theorem metered_report_final {K Q n : ℕ} (B : Fin K→Block 2 2)
    (fits : ∀ p,(B p).controls≤Q) (entry p : Fin K)
    (branch : Fin K→Fin 2→InputSymbol→Symbol→Fin 2→CommandLoop.Jump K)
    (x : Fin n→Bool) (b cap debit j : ℕ) (t u : ℕ→Symbol) (f a : Fin 2)
    (h : Block.Report (B p) x cap b t f j u debit)
    (hFinish : ∀ localPC : Fin (B p).controls, (B p).returned localPC=some f →
      resume (blocks B fits entry branch) x p (mapConfig (Fin.castLE (fits p))
        (alignedAt localPC 0 j u)) a=.accept) :
    ∃ (localPC : Fin (B p).controls) (cost : ℕ), cost≤debit ∧
      MeteredPending (blocks B fits entry branch) x cap
        (mapConfig (pc p) (mapConfig (Fin.castLE (fits p)) (alignedAt localPC 0 j u))) p
        (mapConfig (Fin.castLE (fits p)) (blockAt (B p).source b t)) cost := by
  obtain ⟨localPC,as,hE,hB,hF,hT⟩ := h
  obtain ⟨hE',hB'⟩ := (padded_block_returns B fits entry p branch x
    (blockAt (B p).source b t) (alignedAt localPC 0 j u) as).mpr ⟨hE,hB⟩
  exact ⟨localPC,as.length+1,hT,.final hE' hB' (hFinish localPC hF) rfl⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
