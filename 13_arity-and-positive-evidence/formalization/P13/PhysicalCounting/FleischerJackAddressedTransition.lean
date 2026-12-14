import P13.PhysicalCounting.FleischerJackAddressedFinal

/-! The transition-read arm derives its own physical input address
from the selected state and letter, then reads the actual source cell. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def computeTransitionAddress := bankPlan (dfaReadPlan .transition)
def transitionAddressReady :=
  link computeTransitionAddress.source (fixedAdvance 1) computeTransitionAddress.exit (fun _ => 0)

def addressedTransitionCall (sel : Fin 4↪Fin 128) :=
  link transitionAddressReady (cellLookup sel initZero fjReadPosition fjSeekScratch)
    (secondExit (advanceExit (C:=1))) (fun _ => (cellLookup sel initZero fjReadPosition fjSeekScratch).initial)

def addressedTransitionExit (sel : Fin 4↪Fin 128) :
    Fin (virtualControls (addressedTransitionCall sel))→Bool := secondExit cellLookupExit

theorem dfa_addressed_transition_first {n m : ℕ} (sel : Fin 4↪Fin 128)
    (hOutside : ∀ k, ¬DfaReadTemp (sel k)) (hSep : ∀ k,fjSeekScratch≠sel k)
    (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) (p : Fin n) (a : Fin m)
    (i : Fin ((encodeDfaSource d q₀ final).length+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=m)
    (hW : bankNumbers ws initW=tableBitWidth n) (hState : bankNumbers ws fjReadState=p.val)
    (hLetter : bankNumbers ws fjReadLetter=a.val) (hZ : bankNumbers ws initZero=0)
    (hZero : value (column (sel 0) ws)=0) (hBits : value (column (sel 1) ws)=tableBitWidth n)
    (hOne : value (column (sel 2) ws)=1) (hAcc : value (column (sel 3) ws)=0)
    (hWidthFit : tableBitWidth n<ws.length) (hFit : (encodeDfaSource d q₀ final).length<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    let cap := b+1+128*ws.length
    let pos := (p.val*m+a.val)*tableBitWidth n
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (zs : List (Row 128))
      (j : Fin ((encodeDfaSource d q₀ final).length+2)),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      value (column (sel 3) zs)=(d p a).val ∧ j.val=pos+tableBitWidth n+1 ∧
      (∀ k,k≠fjSeekScratch → ¬DfaReadTemp k → k∉Set.range sel → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit (addressedTransitionCall sel) x (addressedTransitionExit sel)
        (bankAt (addressedTransitionCall sel).initial i b t) as
        (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
          (driveStart (liftDriver sel blockDriver) 3 j (b+1) u)))) ∧
      BoundedTrace (addressedTransitionCall sel) x cap (bankAt (addressedTransitionCall sel).initial i b t) as := by
  let x := dfaSourceInput d q₀ final
  let A := computeTransitionAddress
  let B := cellLookup sel initZero fjReadPosition fjSeekScratch
  let cap := b+1+128*ws.length
  let w := tableBitWidth n
  let pos := (p.val*m+a.val)*w
  have hw : 0<w := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hPos : dfaReadPosition .transition (bankNumbers ws)=pos+1 := by
    simp [dfaReadPosition,hM,hW,hState,hLetter,pos,w]
  have hx := dfa_transition_prefix d q₀ final
  have hTail : pos+w≤(encodeDfaSource d q₀ final).length := (transition_cell_end (w:=w) p a).trans hx.size
  have hAddrFits : dfaReadPosition .transition (bankNumbers ws)<2^ws.length := by
    rw [hPos]
    exact ((show pos+1≤pos+w by omega).trans hTail).trans_lt hFit
  obtain ⟨tA,ys,as,s,hData,hLen,hLA,hRA,hAddr,hKeep,hEA,hBA⟩ :=
    dfa_read_position_first .transition x i b t ws hL hRows hR hZ
      (by rw [hN]; exact Nat.zero_lt_of_lt p.isLt) (by rwa [hW]) hAddrFits
  rw [hPos] at hAddr
  have hZ' := (hKeep initZero (by unfold DfaReadTemp; decide)).trans hZ
  have hSlot (k : Fin 4) : value (column (sel k) ys)=value (column (sel k) ws) := hKeep _ (hOutside k)
  obtain ⟨bs,u,zs,j,_,hBound,hExit,hZs,hLenZ,hVal,hKeepB,_,hLu,hRu,hJ⟩ :=
    dfa_transition_physical_read sel initZero fjReadPosition fjSeekScratch (by decide) hSep
      d q₀ final p a i b tA ys hZ' hAddr ((hSlot 0).trans hZero) ((hSlot 1).trans hBits)
      ((hSlot 2).trans hOne) ((hSlot 3).trans hAcc) (by rwa [hLen]) hLA hData (by rwa [hLen])
  rw [hLen] at hBound hRu
  obtain ⟨hA,hAB⟩ := fixed_advance_replay (C:=1) x i b 1 tA 0 (by decide)
  have hReady := linked_first_exit A.source (fixedAdvance 1) A.exit (advanceExit (C:=1))
    (fun _ => 0) x (0 : Fin 1) hEA hA
  obtain ⟨hReadyB,_⟩ := hEA.chain_bounded A.source (fixedAdvance 1) A.exit
    (fun _ => 0) x (0 : Fin 1) hBA (hAB.mono (show b+1≤cap by dsimp [cap]; omega))
  have hLink : resumeConfig (fun (_ : Fin (virtualControls transitionAddressReady)) => B.initial)
      (mapConfig rightPC (advanceAt (Fin.last 1) i (b+1) tA))=
      mapConfig leftPC (lookupStart fjReadPosition i (b+1) tA) := rfl
  have hAll := linked_first_exit transitionAddressReady B (secondExit (advanceExit (C:=1))) cellLookupExit
    (fun _ => B.initial) x (0 : Fin 1) hReady (hLink.symm ▸ hExit)
  obtain ⟨hAllB,_⟩ := hReady.chain_bounded transitionAddressReady B (secondExit (advanceExit (C:=1)))
    (fun _ => B.initial) x (0 : Fin 1) hReadyB (hLink.symm ▸ hBound)
  exact ⟨_,u,zs,j,hZs,hLenZ.trans hLen,hLu,hRu,hVal,hJ,
    (fun k hk ht hs => (congrArg value (hKeepB k hk hs)).trans (hKeep k ht)),hAll,hAllB⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
