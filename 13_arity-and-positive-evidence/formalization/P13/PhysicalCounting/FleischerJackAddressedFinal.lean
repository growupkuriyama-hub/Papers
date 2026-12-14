import P13.PhysicalCounting.FleischerJackReadAddress
import P13.PhysicalCounting.FleischerJackSourceRead

/-! Compute the address and physically read the selected DFA flag in
one call. This is the first data-dependent branch of the output cell
routine; neither the flag nor its address is supplied by the caller. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev fjSeekScratch : Fin 128 := 97

def computeFinalAddress := bankPlan (dfaReadPlan .finalFlag)
def finalAddressReady :=
  link computeFinalAddress.source (fixedAdvance 1) computeFinalAddress.exit (fun _ => 0)

def addressedFinalCall :=
  link finalAddressReady (lookup initZero fjReadPosition fjSeekScratch) (secondExit (advanceExit (C:=1)))
    (fun _ => (lookup initZero fjReadPosition fjSeekScratch).initial)

def addressedFinalExit :
    Fin (virtualControls addressedFinalCall)→Bool := secondExit lookupExit

theorem dfa_addressed_final_first {n m : ℕ}
    (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) (p : Fin n)
    (i : Fin ((encodeDfaSource d q₀ final).length+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=m)
    (hW : bankNumbers ws initW=tableBitWidth n) (hState : bankNumbers ws fjReadState=p.val)
    (hZ : bankNumbers ws initZero=0) (hFit : (encodeDfaSource d q₀ final).length<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    let cap := b+1+128*ws.length
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (zs : List (Row 128))
      (j : Fin ((encodeDfaSource d q₀ final).length+2)),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,k≠fjSeekScratch → ¬DfaReadTemp k → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit addressedFinalCall x addressedFinalExit (bankAt addressedFinalCall.initial i b t) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
          (observed (.bit (final p)) j b u))))) ∧
      BoundedTrace addressedFinalCall x cap (bankAt addressedFinalCall.initial i b t) as := by
  let x := dfaSourceInput d q₀ final
  let A := computeFinalAddress
  let B := lookup initZero fjReadPosition fjSeekScratch
  let cap := b+1+128*ws.length
  have hPos : dfaReadPosition .finalFlag (bankNumbers ws)=n*(m*tableBitWidth n)+p.val+1 := by
    simp [dfaReadPosition,hN,hM,hW,hState]
  obtain ⟨hPosFits,_⟩ := dfa_final_cell d q₀ final p
  have hAddrFits : dfaReadPosition .finalFlag (bankNumbers ws)<2^ws.length := by
    rw [hPos]
    exact (Nat.succ_le_of_lt hPosFits).trans_lt hFit
  obtain ⟨tA,ys,as,s,hData,hLen,hLA,hRA,hAddr,hKeep,hEA,hBA⟩ :=
    dfa_read_position_first .finalFlag x i b t ws hL hRows hR hZ
      (by rw [hN]; exact Nat.zero_lt_of_lt p.isLt)
      (by rw [hW]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hAddrFits
  rw [hPos] at hAddr
  have hZ' := (hKeep initZero (by unfold DfaReadTemp; decide)).trans hZ
  obtain ⟨bs,u,zs,j,_,_,hBound,hExit,hZs,hLenZ,hLu,hRu,hKeepB⟩ :=
    dfa_final_physical_read initZero fjReadPosition fjSeekScratch (by decide) d q₀ final p
      i b tA ys hZ' hAddr hLA hData (by rwa [hLen])
  rw [hLen] at hBound hRu
  obtain ⟨hA,hAB⟩ := fixed_advance_replay (C:=1) x i b 1 tA 0 (by decide)
  have hReady := linked_first_exit A.source (fixedAdvance 1) A.exit (advanceExit (C:=1))
    (fun _ => 0) x (0 : Fin 1) hEA hA
  obtain ⟨hReadyB,_⟩ := hEA.chain_bounded A.source (fixedAdvance 1) A.exit
    (fun _ => 0) x (0 : Fin 1) hBA (hAB.mono (show b+1≤cap by dsimp [cap]; omega))
  have hLink : resumeConfig (fun (_ : Fin (virtualControls finalAddressReady)) => B.initial)
      (mapConfig rightPC (advanceAt (Fin.last 1) i (b+1) tA))=lookupStart fjReadPosition i (b+1) tA := rfl
  have hAll := linked_first_exit finalAddressReady B (secondExit (advanceExit (C:=1))) lookupExit
    (fun _ => B.initial) x (0 : Fin 1) hReady (hLink.symm ▸ hExit)
  obtain ⟨hAllB,_⟩ := hReady.chain_bounded finalAddressReady B (secondExit (advanceExit (C:=1)))
    (fun _ => B.initial) x (0 : Fin 1) hReadyB (hLink.symm ▸ hBound)
  have hKeep' (k : Fin 128) (hk : k≠fjSeekScratch) (ho : ¬DfaReadTemp k) : bankNumbers zs k=bankNumbers ws k := by
    exact (congrArg value (hKeepB k hk)).trans (hKeep k ho)
  exact ⟨_,u,zs,j,hZs,hLenZ.trans hLen,hLu,hRu,hKeep',hAll,hAllB⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
