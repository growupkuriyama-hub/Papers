import P13.PhysicalCounting.DiagnosticBlankRewound
import P13.PhysicalCounting.DiagnosticPayloadPrefix
import P13.PhysicalCounting.CountingFixedTime

/-! The prepared diagnostic and blank initializer share one literal
input tape. This module states acceptance for represented tables, not
rejection for arbitrary malformed bit strings. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker rewindConfig)
open TwoTrack.CommandLoop

def blankAligned := link blankRewind (fixedAdvance 1) blankRewindExit (fun _ => 0)
def blankAlignedExit : Fin (blankPreparePhase.controls+2+2)→Bool := secondExit (advanceExit (C:=1))

def footerProgram := link (singleChoice blankAligned 2) fixedProgram blankAlignedExit (fun _ => fixedProgram.initial)
def footerMachine := compile footerProgram

abbrev footerControl := controlSize (blankPreparePhase.controls+2+2+13*layerLayout.control)

theorem blank_aligned_first (F : TableFooter) (hv : ValidFooter F) :
    let N := (encodeTableFooter F).length
    let W := diagnosticRegisterWidth (Length.width N)
    let cap := 128+128*W
    let x := footerInput F
    ∃ (t : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1)),
      ws.length=W ∧ Rows t 128 ws ∧ t diagnosticOrigin=marker ∧ t cap=marker ∧
      initialValues F.states F.alphabet F.bits ws ∧
      FirstExit blankAligned x blankAlignedExit (initial blankAligned) as
        (mapConfig rightPC (advanceAt (Fin.last 1) (n:=N) 0 128 t)) ∧
      BoundedTrace blankAligned x cap (initial blankAligned) as := by
  let N := (encodeTableFooter F).length
  let W := diagnosticRegisterWidth (Length.width N)
  let cap := 128+128*W
  let x := footerInput F
  let hPC : Fin (blankPreparePhase.controls+2)→Fin 2 := fun _ => 0
  obtain ⟨t,ws,as,hLen,hRows,hL,hR,hVals,hExit,hBound⟩ :=
    blank_rewind_first F hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
  obtain ⟨hStep,hSpace⟩ := fixed_advance_replay (C:=1) x 0 diagnosticOrigin 1 t 0 (by decide)
  have hResume : resumeConfig hPC (mapConfig rightPC (rewindConfig 1 (n:=N) 0 diagnosticOrigin t))=
      advanceAt (C:=1) 0 0 diagnosticOrigin t := rfl
  obtain ⟨hBound',_⟩ := hExit.chain_bounded blankRewind (fixedAdvance 1) blankRewindExit hPC x
    (0 : Fin 1) hBound (hResume.symm ▸ hSpace.mono (show 128≤cap by simp [cap]))
  have hExit' := linked_first_exit blankRewind (fixedAdvance 1) blankRewindExit advanceExit hPC x
    (0 : Fin 1) hExit (hResume.symm ▸ hStep)
  exact ⟨t,ws,as++[0,0],hLen,hRows,hL,hR,hVals,hExit',hBound'⟩

theorem compiled_blank_footer_test (F : TableFooter) (hv : ValidFooter F)
    (d : Fin F.states→Fin F.alphabet→Fin F.states) (hx : DensePrefix (footerInput F) F.bits d) :
    let N := (encodeTableFooter F).length
    let x := footerInput F
    (∃ as, Within footerMachine x (preparedCap N) (unboundedStart footerMachine) as ∧
        read (unboundedStep footerMachine x) (unboundedStart footerMachine) as=none) ↔ TableCondition d := by
  let N := (encodeTableFooter F).length
  let ell := Length.width N
  let W := diagnosticRegisterWidth ell
  let cap := 128+128*W
  let x := footerInput F
  obtain ⟨t,ws,as,hLen,hRows,hL,hR,hVals,hExit,hBound⟩ := blank_aligned_first F hv
  have hPayload : F.payload.length≤N := by rw [hv.2.2.2.1]; exact hx.size
  have hFits := Length.fits_width N
  have hWidth : F.bits≤ell+1 :=
    hv.2.2.2.2.2.trans (Nat.add_le_add_right (Length.width_min (hPayload.trans_lt hFits)) 1)
  have hPrepared := fixed_prepared_test_on d x hx hv.1 hv.2.1 hv.2.2.1 (valid_footer_fits hv) hWidth
    (hx.size.trans_lt hFits) diagnosticOrigin t ws hLen hVals hL hRows hR
  let start := mapConfig (pc (0 : Fin 13)) (countingLayerAt (n:=N) layerLayout 0 diagnosticOrigin t)
  have hCall := compiled_deterministic_call_iff blankAligned fixedProgram blankAlignedExit
      (fun _ => fixedProgram.initial) x (0 : Fin 2) hExit hBound
  change (∃ as, Within footerMachine x (2*cap+1) (unboundedStart footerMachine) as ∧
    read (unboundedStep footerMachine x) (unboundedStart footerMachine) as=none) ↔ TableCondition d
  have h := hCall.trans ((bounded_compile_from_iff fixedProgram x cap start).symm.trans hPrepared)
  change (∃ as, Within footerMachine x (2*cap+1) (encode (initial footerProgram)) as ∧
      read (unboundedStep footerMachine x) (encode (initial footerProgram)) as=none) ↔ TableCondition d at h
  simpa only [TwoTrack.encode_initial] using h

theorem short_blank_footer_test (F : TableFooter) (hv : ValidFooter F)
    (d : Fin F.states→Fin F.alphabet→Fin F.states) (hx : DensePrefix (footerInput F) F.bits d) :
    let N := (encodeTableFooter F).length
    let x := footerInput F
    (∃ as, as.length+1≤configurationCoefficient 2304 5890 footerControl*(N+1)^(1+1+2304) ∧
      Within footerMachine x (preparedCap N) (unboundedStart footerMachine) as ∧
      read (unboundedStep footerMachine x) (unboundedStart footerMachine) as=none) ↔ TableCondition d := by
  dsimp only
  constructor
  · rintro ⟨as,_,hS,hA⟩
    exact (compiled_blank_footer_test F hv d hx).mp ⟨as,hS,hA⟩
  · intro h
    obtain ⟨as,hS,hA⟩ := (compiled_blank_footer_test F hv d hx).mpr h
    obtain ⟨z,hLen,hS',hA'⟩ := shorten_within_accept footerMachine (footerInput F)
      (unboundedStart footerMachine) as hS hA
    exact ⟨z,hLen.trans (physical_prepared_polynomial_card _ _),hS',hA'⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
