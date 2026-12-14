import P13.PhysicalCounting.FleischerJackPreparedEmitter
import P13.PhysicalCounting.FleischerJackWorkspaceBounds
import P13.PhysicalQueryReturn

/-! Start the whole Fleischer--Jack table emitter from a literal
blank tape: allocate the logarithmic bank, read the source header,
compute output dimensions, rewind, then write the entire table. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value marker)
open DiagnosticColumns

def fjSourceDimensions :=
  link blankDfaSource fjDimensionBank.source blankDfaSourceExit (fun _ => fjDimensionBank.source.initial)
def fjSourceDimensionsExit : Fin (virtualControls fjSourceDimensions)→Bool := secondExit fjDimensionBank.exit

def fjBlankPrepare := link fjSourceDimensions normalizeQueryHeads fjSourceDimensionsExit (fun _ => normalizeQueryHeads.initial)
def fjBlankPrepareExit : Fin (virtualControls fjBlankPrepare)→Bool := secondExit queryHeadsExit
def fjBlankPrepSilent : SourceWriter (virtualControls fjBlankPrepare) 1 :=
  ⟨fjBlankPrepare,fun _ _ _ _ => none⟩

def fjBlankEmitter := linkWriter fjBlankPrepSilent fjPreparedEmitter fjBlankPrepareExit
  (fun _ => fjPreparedEmitter.machine.initial)
def fjBlankEmitterExit : Fin (virtualControls fjBlankEmitter.machine)→Bool := secondExit fjPreparedEmitterExit

set_option maxHeartbeats 2000000 in
theorem fj_blank_prepare_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    let N := (encodeDfaSource d q₀ final).length
    let w := diagnosticRegisterWidth (Length.width N)
    let cap := 128+128*w
    let x := dfaSourceInput d q₀ final
    ∃ t ws as, Rows t 128 ws ∧ ws.length=w ∧ t diagnosticOrigin=marker ∧ t cap=marker ∧
      FjSourceRegisters ws n m q₀.val ∧ FjPayloadRegisters ws n m 0 ∧
      FirstExit fjBlankPrepare x fjBlankPrepareExit (initial fjBlankPrepare) as
        (mapConfig rightPC (mapConfig rightPC (advanceAt (Fin.last 1) 0 128 t))) ∧
      BoundedTrace fjBlankPrepare x cap (initial fjBlankPrepare) as := by
  let N := (encodeDfaSource d q₀ final).length
  let w := diagnosticRegisterWidth (Length.width N)
  let cap := 128+128*w
  let x := dfaSourceInput d q₀ final
  let b := diagnosticOrigin
  obtain ⟨tA,wA,as,pA,j,hDataA,hLenA,hLA,hRA,hPC,hWidth,hAlpha,hState,_,hKeepA,hEA,hBA⟩ :=
    blank_dfa_source_first d q₀ final
  obtain ⟨_,hS,hAl,hP,hWI,hWO⟩ := fj_workspace_bounds d q₀ final
  have hn : 0<n := Nat.zero_lt_of_lt q₀.isLt
  have hZA : bankNumbers wA initZero=0 := by
    have h := hKeepA initZero (by decide) (by decide) (by decide) (by decide)
    simpa (disch := decide) [bankNumbers,show initZero.val≠0 by decide] using h
  have hOA : bankNumbers wA fjOutputOrdinal=0 := by
    have h := hKeepA fjOutputOrdinal (by decide) (by decide) (by decide) (by decide)
    simpa [bankNumbers,show fjOutputOrdinal.val≠0 by decide] using h
  have hR₁ : tA (b+1+128*wA.length)=marker := by
    rw [hLenA]; exact hRA
  obtain ⟨tB,wB,bs,pB,hDataB,hLenB,hLB,hRB,hCount,hLetters,hWidthB,hStride,hPayload,
      hReset0,hReset1,hLast,hOne,hKeepB,hEB,hBB⟩ :=
    fj_dimension_bank_first x j b tA wA n m hn hState hAlpha hZA
      (by rwa [hLenA]) (by rwa [hLenA]) (by rwa [hLenA]) (by rwa [hLenA]) hLA hDataA hR₁
  have hSource : FjSourceRegisters wB n m q₀.val :=
    ⟨(hKeepB _ (by unfold FjDimensionTemp; decide)).trans hState,
     (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hAlpha,
     (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hWidth,
     (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hPC,
     (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hZA,hOne⟩
  have hRegisters : FjPayloadRegisters wB n m 0 :=
    ⟨hStride,hWidthB,hPayload,hReset0,hReset1,hLast,
      (hKeepB _ (by unfold FjDimensionTemp; decide)).trans hOA,hCount,hLetters⟩
  rw [hLenA] at hRB hBB
  have hDims := linked_first_exit blankDfaSource fjDimensionBank.source blankDfaSourceExit fjDimensionBank.exit
    (fun _ => fjDimensionBank.source.initial) x (0 : Fin 1) hEA hEB
  obtain ⟨hDimB,_⟩ := hEA.chain_bounded blankDfaSource fjDimensionBank.source blankDfaSourceExit
    (fun _ => fjDimensionBank.source.initial) x (0 : Fin 1) hBA hBB
  have hc : b+1≤cap := by change 128≤128+128*w; omega
  obtain ⟨cs,_,hCS,hCE⟩ := query_heads_return x j b tB hc
  have hMid : resumeConfig (fun (_ : Fin (virtualControls fjSourceDimensions)) => normalizeQueryHeads.initial)
      (mapConfig rightPC (bankAt pB j b tB))=mapConfig leftPC (Counter.rewindConfig 0 j b tB) := rfl
  have hLastExit := linked_first_exit fjSourceDimensions normalizeQueryHeads fjSourceDimensionsExit queryHeadsExit
    (fun _ => normalizeQueryHeads.initial) x (0 : Fin 1) hDims (hMid.symm ▸ hCE)
  obtain ⟨hLastB,_⟩ := hDims.chain_bounded fjSourceDimensions normalizeQueryHeads fjSourceDimensionsExit
    (fun _ => normalizeQueryHeads.initial) x (0 : Fin 1) hDimB (hMid.symm ▸ hCS)
  exact ⟨tB,wB,_,hDataB,hLenB.trans hLenA,hLB,hRB,hSource,hRegisters,hLastExit,hLastB⟩

theorem fj_blank_emitter_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    let N := (encodeDfaSource d q₀ final).length
    let cap := 128+128*diagnosticRegisterWidth (Length.width N)
    let x := dfaSourceInput d q₀ final
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    ∃ u pc debit, WriterCall fjBlankEmitter x fjBlankEmitterExit cap debit
      (initial fjBlankEmitter.machine) (alignedAt pc 0 128 u) (encodeTableFooter F) := by
  let N := (encodeDfaSource d q₀ final).length
  let cap := 128+128*diagnosticRegisterWidth (Length.width N)
  let x := dfaSourceInput d q₀ final
  obtain ⟨t,ws,as,hRows,hLen,hL,hR,hS,hP,hE,hB⟩ := fj_blank_prepare_first d q₀ final
  obtain ⟨hFit,hSize,_,_,hWI,hWO⟩ := fj_workspace_bounds d q₀ final
  let pc : Fin (virtualControls fjBlankPrepare) := rightPC (rightPC (Fin.last 1))
  have hPre : WriterCall fjBlankPrepSilent x fjBlankPrepareExit cap as.length (initial fjBlankPrepare)
      (alignedAt pc 0 128 t) [] :=
    ⟨⟨as,le_rfl,hE,hB,silent_emission fjBlankPrepSilent x _ as (fun _ _ _ _ => rfl)⟩⟩
  obtain ⟨u,pc',d',hWriter⟩ :=
    fj_prepared_emitter_first d q₀ final diagnosticOrigin t ws hS hP (by rwa [hLen]) (by rwa [hLen])
      (by rwa [hLen]) (by rwa [hLen]) hL hRows (by rwa [hLen])
  rw [hLen] at hWriter
  have hLink := WriterCall.link (resume:=fun _ => fjPreparedEmitter.machine.initial) 0 hPre hWriter
  exact ⟨u,rightPC pc',as.length+d'+1,hLink⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
