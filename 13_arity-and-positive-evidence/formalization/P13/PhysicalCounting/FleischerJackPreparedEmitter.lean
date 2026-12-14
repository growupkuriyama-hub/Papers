import P13.PhysicalCounting.FleischerJackPayloadLoop
import P13.PhysicalFooterWriter

/-! Join the exact physical payload and footer. This is the whole
printed transformation table, not a single-bit oracle. The input
and prepared bank are shared between the two routines. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value marker)
open DiagnosticColumns

def fjPreparedFooter := footerWriter initZero fjFooterStates fjFooterLabels fjOutWidthCol
def fjPreparedEmitter := linkWriter fjPayloadLoop fjPreparedFooter fjCycleDone
  (fun _ => fjPreparedFooter.machine.initial)
def fjPreparedEmitterExit : Fin (virtualControls fjPreparedEmitter.machine)→Bool := secondExit (footerExit (C:=128))

theorem fj_prepared_emitter_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hS : FjSourceRegisters ws n m q₀.val)
    (hP : FjPayloadRegisters ws n m 0) (hWI : tableBitWidth n<ws.length) (hWO : fjWidth n<ws.length)
    (hFit : (encodeDfaSource d q₀ final).length<2^ws.length) (hSize : fjStates n<2^ws.length)
    (hL : t b=marker) (hData : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    ∃ u pc debit, WriterCall fjPreparedEmitter x fjPreparedEmitterExit (b+1+128*ws.length) debit
      (alignedAt fjPreparedEmitter.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u) (encodeTableFooter F) := by
  let x := dfaSourceInput d q₀ final
  obtain ⟨tA,ys,e,pcA,hA,hRowsA,hLenA,hLA,hRA,hSA,hPA⟩ :=
    fj_payload_loop_first d q₀ final b t ws hS hP hWI hWO hFit hSize hL hData hR
  obtain ⟨u,out,hB,_,_,_,_,_,_,_,_⟩ :=
    footer_writer_call initZero fjFooterStates fjFooterLabels fjOutWidthCol
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      x 0 b tA ys (fjStates n) (fjLabels n m) (fjWidth n) hSA.zero hPA.states hPA.labels hPA.outWidth
      hLA hRowsA (by rwa [hLenA])
  rw [hLenA] at hB
  have hLink := WriterCall.link (resume:=fun _ => fjPreparedFooter.machine.initial) 0 hA hB
  have hWord : fjNumericPayload n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final)++
      (unaryText (fjStates n)++unaryText (fjLabels n m)++unaryText (fjWidth n)) =
      encodeTableFooter (tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)) := by
    exact fj_numeric_encoding_exact d q₀ final
  rw [hWord] at hLink
  exact ⟨u,_,_,hLink⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
