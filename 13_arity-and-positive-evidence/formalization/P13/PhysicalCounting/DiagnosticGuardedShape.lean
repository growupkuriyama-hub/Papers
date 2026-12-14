import P13.PhysicalCounting.DiagnosticShapeGate
import P13.PhysicalCounting.TwoTrackGuardedCall

/-! Route the actual blank-start shape verdict into a supplied
continuation. A malformed length cannot enter that continuation. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def shapeOK (p : Fin (ShapeCompareControl 22 8)) : Bool :=
  !shapeBad (extra:=22) (pad:=8) p

def blankShapeThen {r : ℕ} (K : Source r 2) (entry : Fin r) :=
  guardedCall (blankShapeCheck 22 8) K (blankShapeExit 22 8) shapeOK (fun _ => entry)

theorem compiled_blank_shape_guarded {r : ℕ} (K : Source r 2) (entry : Fin r) (F : TableFooter) :
    let N := (encodeTableFooter F).length
    let W := diagnosticRegisterWidth (Length.width N)
    let cap := 128+128*W
    let x := footerInput F
    let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
    let M := blankShapeThen K entry
    ∃ (t : ℕ→Symbol) (ws : List (Row 128)), ws.length=W ∧ Rows t 128 ws ∧
      t diagnosticOrigin=marker ∧ t cap=marker ∧
      (∀ p,p≠productScratch → p≠totalCol → p≠strideCol → p≠payloadLenCol →
        p≠initN → p≠initM → p≠initW → value (column p ws)=if p.val=0 then N else 0) ∧
      value (column initN ws)=F.states ∧ value (column initM ws)=F.alphabet ∧
      value (column initW ws)=F.bits ∧ value (column strideCol ws)=F.alphabet*F.bits ∧
      value (column payloadLenCol ws)=F.states*(F.alphabet*F.bits) ∧
      value (column totalCol ws)=F.states*(F.alphabet*F.bits)+(F.states+F.alphabet+F.bits+3) ∧
      ((∃ as, Within M x (2*cap+1) (unboundedStart M) as ∧
           read (unboundedStep M x) (unboundedStart M) as=none) ↔
        F.payload.length=F.states*(F.alphabet*F.bits) ∧
        ∃ v, BoundedTrace K x cap (bankAt entry i diagnosticOrigin t) v ∧
          read (TwoTrack.step K x) (bankAt entry i diagnosticOrigin t) v=none) := by
  let N := (encodeTableFooter F).length
  let W := diagnosticRegisterWidth (Length.width N)
  let cap := 128+128*W
  let x := footerInput F
  let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  let A := blankShapeCheck 22 8
  let f := fun (_ : Fin (ShapeCompareControl 22 8)) => entry
  obtain ⟨bad,t,ws,as,hOK,hLen,hRows,hL,hR,hStride,hPayload,hW,hM,hN,hOther,hTotal,hE,hB⟩ :=
    blank_shape_first F 22 8 (by decide) (by decide)
  let pc : Fin (ShapeCompareControl 22 8) := rightPC (rightPC ((Wide.codec 128).symm (Wide.done bad)))
  have hEq : Length.width N+22+Length.width N*8=W := by simp [W,diagnosticRegisterWidth]; omega
  rw [hEq] at hLen hR hB
  have hPhase : FirstExit A x (blankShapeExit 22 8) (initial A) as
      (some (some (pc,i,diagnosticOrigin,t))) := hE
  have hTest := compiled_guarded_call_iff A K (blankShapeExit 22 8) shapeOK f x hPhase hB
  have hAllow : shapeOK pc=true ↔ F.payload.length=F.states*(F.alphabet*F.bits) := by
    unfold shapeOK
    rw [show shapeBad (extra:=22) (pad:=8) pc=bad from shape_bad_exact bad]
    exact (show (!bad)=true ↔ bad=false by cases bad <;> decide).trans hOK
  refine ⟨t,ws,hLen,hRows,hL,hR,hOther,hN,hM,hW,hStride,hPayload,hTotal,?_⟩
  let L := link (singleChoice A 2) (CommandLoop.pad (Nat.le_succ r) K) (blankShapeExit 22 8) (guardPC shapeOK f)
  change (∃ as, Within (compile L) x (2*cap+1) (encode (initial L)) as ∧
      read (unboundedStep (compile L) x) (encode (initial L)) as=none) ↔ _ at hTest
  simpa only [TwoTrack.encode_initial,hAllow] using hTest

end P13.Diagnostics.Indexed.PhysicalAdapter
