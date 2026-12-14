import P13.PhysicalCounting.DiagnosticBlankShape
import P13.PhysicalCounting.TwoTrackDeterministicCall

/-! Physical rejection of a footer's inconsistent payload length.
This is the first validation gate, not a test of dimensions or cells. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide

abbrev ShapeCompareControl (extra pad : ℕ) :=
  (BlankFooterControl extra pad+productsControl)+
    (((2+(shapeCopies.length+1)*Wide.size 128)+(shapeTerms.length+1)*Wide.size 128)+Wide.size 128)

def shapeBad {extra pad : ℕ} (s : Fin (ShapeCompareControl extra pad)) : Bool :=
  match finSumFinEquiv.symm s with
  | .inl _ => true
  | .inr p =>
    match finSumFinEquiv.symm p with
    | .inl _ => true
    | .inr c => match Wide.codec 128 c with
      | .inr (.inr (.inr (.inr b))) => b
      | _ => true

theorem shape_bad_exact {extra pad : ℕ} (bad : Bool) :
    shapeBad (extra:=extra) (pad:=pad) (rightPC (rightPC ((Wide.codec 128).symm (Wide.done bad))))=bad := by
  simp [shapeBad,rightPC,Wide.done]

def shapeVerdict : Source 2 2 where
  initial := 0
  action q _ _ _ := if q=0 then .accept else .reject

private def shapeLabel (b : Bool) : Fin 2 := if b then 1 else 0

def shapeVerifier :=
  link (singleChoice (blankShapeCheck 22 8) 2) shapeVerdict (blankShapeExit 22 8)
    (shapeLabel ∘ shapeBad (extra:=22) (pad:=8))

private theorem shape_verdict_exact {N cap : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (pos : ℕ) (t : ℕ→Symbol) (bad : Bool) (hPos : pos≤cap) :
    let start : Config 2 N := some (some (shapeLabel bad,i,pos,t))
    (∃ as, BoundedTrace shapeVerdict x cap start as ∧ read (TwoTrack.step shapeVerdict x) start as=none) ↔
      bad=false := by
  dsimp only
  cases bad
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    refine ⟨[0],.cons hPos ?_,?_⟩
    · change BoundedTrace shapeVerdict x cap none []
      exact .nil (Nat.zero_le _)
    · rfl
  · refine ⟨?_,fun h => by cases h⟩
    rintro ⟨as,_,h⟩
    cases as with
    | nil => cases h
    | cons a as =>
      change read (TwoTrack.step shapeVerdict x) (some none) as=none at h
      have hReject (as : List (Fin 2)) :
          read (TwoTrack.step shapeVerdict x) (some none) as=some none := by
        induction as with
        | nil => rfl
        | cons a as ih => exact ih
      rw [hReject] at h
      cases h

theorem compiled_blank_shape_test (F : TableFooter) :
    let N := (encodeTableFooter F).length
    let cap := 128+128*diagnosticRegisterWidth (Length.width N)
    let x := footerInput F
    let M := compile shapeVerifier
    (∃ as, Within M x (2*cap+1) (unboundedStart M) as ∧
      read (unboundedStep M x) (unboundedStart M) as=none) ↔
      F.payload.length=F.states*(F.alphabet*F.bits) := by
  let N := (encodeTableFooter F).length
  let cap := 128+128*diagnosticRegisterWidth (Length.width N)
  let x := footerInput F
  let i : Fin (N+2) := ⟨sepStates F,by have := footer_length F; unfold sepWidth sepAlphabet at *; omega⟩
  obtain ⟨bad,t,ws,as,hOK,hLen,hRows,hL,hR,hS,hP,hW,hM,hN,hRest,hTotal,hExit,hBound⟩ :=
    blank_shape_first F 22 8 (by decide) (by decide)
  have hCap : 128+128*(Length.width N+22+Length.width N*8)=cap := by
    simp [cap,diagnosticRegisterWidth]
    omega
  change BoundedTrace (blankShapeCheck 22 8) x (128+128*(Length.width N+22+Length.width N*8))
    (initial (blankShapeCheck 22 8)) as at hBound
  rw [hCap] at hBound
  let f := shapeLabel ∘ shapeBad (extra:=22) (pad:=8)
  have hCall := compiled_deterministic_call_iff (blankShapeCheck 22 8) shapeVerdict (blankShapeExit 22 8)
    f x 0 hExit hBound
  have hResume : resumeConfig f (mapConfig rightPC (mapConfig rightPC
      (Wide.active (C:=128) (Wide.done bad) i diagnosticOrigin t))) =
      some (some (shapeLabel bad,i,diagnosticOrigin,t)) := by
    simp [resumeConfig,mapConfig,Wide.active,f,shape_bad_exact]
  dsimp only at hCall
  rw [hResume] at hCall
  have hBound' : diagnosticOrigin≤cap := by unfold cap diagnosticOrigin; omega
  have h := hCall.trans ((shape_verdict_exact x i diagnosticOrigin t bad hBound').trans hOK)
  change (∃ as, Within (compile shapeVerifier) x (2*cap+1) (encode (initial shapeVerifier)) as ∧
      read (unboundedStep (compile shapeVerifier) x) (encode (initial shapeVerifier)) as=none) ↔ _ at h
  simpa only [TwoTrack.encode_initial] using h

end P13.Diagnostics.Indexed.PhysicalAdapter
