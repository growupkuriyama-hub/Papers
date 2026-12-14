import P13.PhysicalCounting.FleischerJackAddressedFinal
import P13.PhysicalCounting.AlignedBankPhase
import P13.PhysicalQueryReturn

/-! Return an actual source final flag to an aligned caller. The
addressed read chooses the literal bit and the return publishes it
as a Boolean register before rewinding the input. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open DiagnosticColumns

abbrev fjFinalOne : Fin 128 := 108
abbrev fjFinalColumn : Fin 128 := 98

def fjFinalReadEntry := markerEntry _ addressedFinalCall

def fjFinalReaderExit : Fin (virtualControls fjFinalReadEntry)→Bool :=
  markerEntryExit addressedFinalExit

def fjFinalReaderBit : Fin (virtualControls fjFinalReadEntry)→Bool :=
  secondExit (secondExit (secondExit (secondExit (secondExit (secondExit
    (fun p : Fin 4 => decide (p=2)))))))

theorem fj_final_reader_bit (f : Bool) :
    fjFinalReaderBit (rightPC (rightPC (rightPC (rightPC (rightPC (rightPC
      (TwoTrack.Counter.symbolPC (.bit f)))))) ))=f := by
  cases f <;> simp [fjFinalReaderBit,secondExit,rightPC,TwoTrack.Counter.symbolPC]

def fjFinalQuery := boolQueryCall fjFinalReadEntry fjFinalReaderExit fjFinalReaderBit initZero fjFinalOne fjFinalColumn

theorem fj_final_query_first {n m : ℕ}
    (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) (p : Fin n)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=m)
    (hW : bankNumbers ws initW=tableBitWidth n) (hState : bankNumbers ws fjReadState=p.val)
    (hZero : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjFinalOne=1)
    (hFit : (encodeDfaSource d q₀ final).length<2^ws.length)
    (hL : t b=marker) (hData : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    let cap := b+1+128*ws.length
    ∃ u zs debit, AlignedRun fjFinalQuery x 0 (b+1) cap debit t u ∧
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      bankNumbers zs fjFinalColumn=(if final p then 1 else 0) ∧
      ∀ k,k≠fjFinalColumn → k≠fjSeekScratch → ¬DfaReadTemp k → bankNumbers zs k=bankNumbers ws k := by
  let x := dfaSourceInput d q₀ final
  let cap := b+1+128*ws.length
  obtain ⟨as,tA,wA,j,hRowsA,hLenA,hLA,hRA,hKeepA,hEA,hBA⟩ :=
    dfa_addressed_final_first d q₀ final p 0 b t ws hN hM hW hState hZero hFit hL hData hR
  obtain ⟨hE,hB⟩ := marker_entry_first addressedFinalCall addressedFinalExit x 0 b t
    (show b+1≤cap by dsimp [cap]; omega) hEA hBA
  let code : Fin (virtualControls fjFinalReadEntry) := rightPC (rightPC (rightPC (rightPC (rightPC (rightPC (TwoTrack.Counter.symbolPC (.bit (final p))))))))
  have hEnter : mapConfig (rightPC (q:=2))
      (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
        (Wide.observed (.bit (final p)) j b tA)))))=alignedAt code j b tA := rfl
  rw [hEnter] at hE
  have hB' : BoundedTrace fjFinalReadEntry x (b+1+128*wA.length)
      (alignedAt fjFinalReadEntry.initial 0 (b+1) t) ([0,0]++as) := by
    rw [hLenA]
    exact hB
  have hRA' : tA (b+1+128*wA.length)=marker := by rw [hLenA]; exact hRA
  have hZ : value (column initZero wA)=0 :=
    (hKeepA initZero (by decide) (by unfold DfaReadTemp; decide)).trans hZero
  have hO : value (column fjFinalOne wA)=1 :=
    (hKeepA fjFinalOne (by decide) (by unfold DfaReadTemp; decide)).trans hOne
  obtain ⟨u,zs,hRun,hRows,hLen,hVal,hKeep,hL',hR'⟩ :=
    bool_query_return fjFinalReadEntry fjFinalReaderExit fjFinalReaderBit initZero fjFinalOne fjFinalColumn x
      b (([0,0]++as).length) t tA wA code j ([0,0]++as) le_rfl hB' hE hZ hO hLA hRowsA hRA'
  rw [hLenA] at hRun hR'
  have hBit : fjFinalReaderBit code=final p := fj_final_reader_bit _
  rw [hBit] at hVal
  refine ⟨u,zs,_,hRun,hRows,hLen.trans hLenA,hL',hR',hVal,?_⟩
  intro k hk hs ht
  exact (congrArg value (hKeep k hk)).trans (hKeepA k hs ht)

end P13.Diagnostics.Indexed.PhysicalAdapter
