import P13.PhysicalCounting.FleischerJackSourceWidthGate
import P13.PhysicalCounting.FleischerJackSourceDomain
import P13.PhysicalCounting.FleischerJackRawTransitionSweep

import Mathlib.Tactic.Linarith
/-! The complete numeric path after an exact source payload-shape
test: domain, canonical width, then the transition-only scan. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def sourceNumericThen {r : ℕ} (K : Source r 2) :=
  advanceThen (sourceDomainThen (retreatThen (sourceWidthThen (sweepFooterThen K))))

def SourceNumericTemp (k : Fin 128) : Prop :=
  WidthTemporary k ∨ k=sourceFlagUnit ∨ k=productScratch

theorem source_count_fits {N W n m : ℕ} (hn : n≤N) (hm : m≤N) (hW : 2*Length.width N≤W) :
    n*m<2^W := by
  have hFit := Length.fits_width N
  have hb : (N+1)^2≤2^W := by
    calc
      _ ≤ (2^Length.width N)^2 := Nat.pow_le_pow_left hFit _
      _ = 2^(2*Length.width N) := by rw [←pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hW
  exact (Nat.mul_le_mul hn hm).trans_lt (lt_of_lt_of_le (by nlinarith) hb)

set_option maxHeartbeats 1000000 in
theorem source_numeric_then_frame {r : ℕ} (K : Source r 2)
    {raw : List Bool} {F : DfaSourceFields} (hp : parseSourceFields raw=some F)
    (hShape : F.table.payload.length=F.table.states*(F.table.alphabet*F.table.bits)+F.table.states)
    (i : Fin (raw.length+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0)
    (hq : bankNumbers ws initStartState=F.start) (hn : bankNumbers ws initN=F.table.states)
    (hm : bankNumbers ws initM=F.table.alphabet) (hw : bankNumbers ws initW=F.table.bits)
    (hLen : ws.length=diagnosticRegisterWidth (Length.width raw.length)) :
    let cap := b+1+128*ws.length
    let x := listInput raw
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (j : Fin (raw.length+2)),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,¬SourceNumericTemp k → bankNumbers zs k=bankNumbers ws k) ∧
      (ValidSourceFields F → j.val=F.table.states*(F.table.alphabet*F.table.bits)+1) ∧
      (BankAccepts (sourceNumericThen K) x cap i b t ↔
        ValidSourceFields F ∧ BankAccepts K x cap j b u) := by
  let cap := b+1+128*ws.length
  let x := listInput raw
  let S := sweepFooterThen K
  let W := sourceWidthThen S
  let R := retreatThen W
  let D := sourceDomainThen R
  have hb : b+1≤cap := by dsimp [cap]; omega
  have hAdv := bank_advance_then D x i b t hb
  obtain ⟨u,us,hData,hLenU,hLU,hRU,hKeep,hD⟩ :=
    source_domain_then_frame R x i b t ws hz hL hRows hR
  rw [hq,hn,hm] at hD
  have hDR := hAdv.trans hD
  obtain ⟨hNs,hMs,_,_⟩ := source_fields_le_raw_length hp
  by_cases hDomain : F.start<F.table.states ∧ 0<F.table.alphabet
  · have hWU := congrArg value (hKeep initW (by decide))
    have hNU := congrArg value (hKeep initN (by decide))
    have hMU := congrArg value (hKeep initM (by decide))
    have hZU := congrArg value (hKeep initZero (by decide))
    change bankNumbers us initW=bankNumbers ws initW at hWU
    change bankNumbers us initN=bankNumbers ws initN at hNU
    change bankNumbers us initM=bankNumbers ws initM at hMU
    change bankNumbers us initZero=bankNumbers ws initZero at hZU
    rw [hw] at hWU
    rw [hn] at hNU
    rw [hm] at hMU
    rw [hz] at hZU
    have hPos : 0<bankNumbers us initN := hNU.symm ▸ (Nat.zero_lt_of_lt hDomain.1)
    have hWidthFit : Length.width (bankNumbers us initN-1)<us.length := by
      rw [hNU,hLenU,hLen]
      have hSmall : F.table.states-1<2^Length.width raw.length :=
        ((Nat.sub_le _ _).trans hNs).trans_lt (Length.fits_width _)
      have hLe := Length.width_min hSmall
      unfold diagnosticRegisterWidth
      omega
    have hRet := bank_retreat_then W x i b u hb
    obtain ⟨v,vs,hDataV,hLenV,hLV,hRV,hTemps,hKeepV,hWV⟩ :=
      source_width_then_frame S x i b u us hLU hData (by rwa [hLenU]) hZU hPos hWidthFit
    rw [hLenU] at hRV hWV
    rw [hNU,hWU] at hWV
    have hBefore := hDR.trans (and_congr Iff.rfl (and_congr Iff.rfl (hRet.trans hWV)))
    by_cases hCanonical : F.table.bits=tableBitWidth F.table.states
    · have hNV := (hKeepV initN (by unfold WidthTemporary; decide) (by decide)).trans hNU
      have hMV := (hKeepV initM (by unfold WidthTemporary; decide) (by decide)).trans hMU
      have hWV' := (hKeepV initW (by unfold WidthTemporary; decide) (by decide)).trans hWU
      have hZV := (hKeepV initZero (by unfold WidthTemporary; decide) (by decide)).trans hZU
      have hFitV : F.table.bits<vs.length := by
        rw [hCanonical,hLenV,hLenU,hLen]
        have hSmall : F.table.states-1<2^Length.width raw.length :=
          ((Nat.sub_le _ _).trans hNs).trans_lt (Length.fits_width _)
        have hLe := Length.width_min hSmall
        unfold tableBitWidth diagnosticRegisterWidth
        omega
      have hCount : F.table.states*F.table.alphabet<2^vs.length := by
        apply source_count_fits hNs hMs
        rw [hLenV,hLenU,hLen]
        unfold diagnosticRegisterWidth
        omega
      obtain ⟨z,zs,j,hDataZ,hLenZ,hLZ,hRZ,hKeepZ,hJ,hS⟩ :=
        raw_source_sweep_continuation K hp hShape hDomain.2 i b v vs hLV hDataV
          (by rw [hLenV,hLenU]; exact hRV) hZV hTemps hNV hMV hWV' hCount hFitV
      rw [hLenV,hLenU] at hRZ hS
      have hFrame (k : Fin 128) (hk : ¬SourceNumericTemp k) : bankNumbers zs k=bankNumbers ws k := by
        simp only [SourceNumericTemp,not_or] at hk
        have hScratch : k≠widthScratch := fun he => hk.1 (.inr (.inr (.inr (.inr he))))
        exact (hKeepZ k hk.2.2).trans ((hKeepV k hk.1 hk.2.1).trans (congrArg value (hKeep k hScratch)))
      refine ⟨z,zs,j,hDataZ,hLenZ.trans (hLenV.trans hLenU),hLZ,hRZ,hFrame,fun h => hJ h.2.2.2.2,?_⟩
      exact (hBefore.trans (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl hS)))).trans
        ⟨fun h => ⟨⟨h.2.1,h.1,h.2.2.1,hShape,h.2.2.2.1⟩,h.2.2.2.2⟩,
          fun h => ⟨h.1.2.1,h.1.1,h.1.2.2.1,h.1.2.2.2.2,h.2⟩⟩
    · have hV : ¬ValidSourceFields F := fun h => hCanonical h.2.2.1
      exact ⟨t,ws,i,hRows,rfl,hL,hR,(fun _ _ => rfl),fun h => (hV h).elim,
        ⟨fun h => (hCanonical (hBefore.mp h).2.2.1).elim,fun h => (hV h.1).elim⟩⟩
  · have hV : ¬ValidSourceFields F := fun h => hDomain ⟨h.2.1,h.1⟩
    exact ⟨t,ws,i,hRows,rfl,hL,hR,(fun _ _ => rfl),fun h => (hV h).elim,
      ⟨fun h => (hDomain ⟨(hDR.mp h).1,(hDR.mp h).2.1⟩).elim,fun h => (hV h.1).elim⟩⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
