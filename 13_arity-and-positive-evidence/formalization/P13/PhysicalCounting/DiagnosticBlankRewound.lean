import P13.PhysicalCounting.DiagnosticBlankPrepared

/-! Move the actual input head from the first footer delimiter back
to the left marker, without changing the exact initial bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker rewindInput rewindConfig rewindExit)

def blankRewind := link blankPrepare rewindInput blankPrepareExit (fun _ => 0)

def blankRewindExit : Fin (blankPreparePhase.controls+2) → Bool := secondExit rewindExit

theorem blank_rewind_first (d : TableFooter)
    (hn : 0<d.states) (hm : 0<d.alphabet) (hw : 0<d.bits)
    (hShape : d.payload.length=d.states*(d.alphabet*d.bits)) :
    let N := (encodeTableFooter d).length
    let W := diagnosticRegisterWidth (Length.width N)
    let cap := 128+128*W
    let x := footerInput d
    ∃ (u : ℕ→Symbol) (ws : List (Row 128)) (as : List (Fin 1)),
      ws.length=W ∧ Rows u 128 ws ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      DiagnosticColumns.initialValues d.states d.alphabet d.bits ws ∧
      FirstExit blankRewind x blankRewindExit (initial blankRewind) as
        (mapConfig rightPC (rewindConfig 1 (n:=N) 0 diagnosticOrigin u)) ∧
      BoundedTrace blankRewind x cap (initial blankRewind) as := by
  let N := (encodeTableFooter d).length
  let W := diagnosticRegisterWidth (Length.width N)
  let cap := 128+128*W
  let x := footerInput d
  let b := diagnosticOrigin
  let e : Fin (N+2) := ⟨sepStates d,by have := footer_length d; unfold sepWidth sepAlphabet at *; omega⟩
  let f : Fin blankPreparePhase.controls→Fin 2 := fun _ => 0
  obtain ⟨u,ws,as,p,hLen,hRows,hL,hR,hInit,hExit,hBound⟩ := blank_prepared_bank_first d hn hm hw hShape
  have hRewind := Counter.rewind_first_exit x e b u
  have hSpace := rewind_bound x (rewindConfig 0 e b u)
    (show b≤cap by dsimp [b,cap,diagnosticOrigin]; omega) (List.replicate (e.val+1) (0 : Fin 1))
  have hAlign : resumeConfig f (mapConfig rightPC (bankAt p e b u))=rewindConfig 0 e b u := rfl
  have hExit' := linked_first_exit blankPrepare rewindInput blankPrepareExit rewindExit f x (0 : Fin 1)
    hExit (hAlign.symm ▸ hRewind)
  obtain ⟨hBound',_⟩ := hExit.chain_bounded blankPrepare rewindInput blankPrepareExit f x (0 : Fin 1)
    hBound (hAlign.symm ▸ hSpace)
  exact ⟨u,ws,as++0::List.replicate (e.val+1) 0,hLen,hRows,hL,hR,hInit,hExit',hBound'⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
