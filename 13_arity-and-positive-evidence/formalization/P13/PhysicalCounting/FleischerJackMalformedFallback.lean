import P13.PhysicalCounting.FleischerJackReductionClosed

/-! A constant negative target and its physical write-only realization.
This is the rejecting-source output branch, independently of which
validator eventually selects it. It does not inspect the input. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open DiagnosticColumns

def literalSourceWriter (bits : List Bool) : SourceWriter (bits.length+1) 1 :=
  ⟨⟨0,fun p _ sym _ =>
    if h : p.val<bits.length then .next ⟨p.val+1,by omega⟩ sym .stay .stay
    else .accept⟩,fun p _ _ _ => bits[p.val]?⟩

private theorem literal_step_next (bits : List Bool) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) {p : Fin (bits.length+1)}
    (hp : p.val<bits.length) (a : Fin 1) :
    TwoTrack.step (literalSourceWriter bits).machine x (bankAt p i b t) a=
      bankAt ⟨p.val+1,by omega⟩ i b t := by
  simp [literalSourceWriter,TwoTrack.step,bankAt,hp,move,moveNat,Counter.put_same]

private theorem literal_step_accept (bits : List Bool) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) {p : Fin (bits.length+1)}
    (hp : ¬p.val<bits.length) (a : Fin 1) :
    TwoTrack.step (literalSourceWriter bits).machine x (bankAt p i b t) a=none := by
  simp [literalSourceWriter,TwoTrack.step,bankAt,hp]

private theorem literal_output_stops {q N : ℕ} (W : SourceWriter q 1) (x : Fin N→Bool)
    (as : List (Fin 1)) :
    emission (TwoTrack.step W.machine x) (W.outputAt x) none as=[] := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

private theorem literal_virtual_accept_absorbs {q N : ℕ} (M : Source q 1) (x : Fin N→Bool)
    (as : List (Fin 1)) : read (TwoTrack.step M x) none as=none := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

theorem literal_virtual_output (bits : List Bool) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (p : Fin (bits.length+1)) (as : List (Fin 1)) :
    let W := literalSourceWriter bits
    let start := bankAt p i b t
    (read (TwoTrack.step W.machine x) start as=none ↔ bits.length+1-p.val≤as.length) ∧
    (read (TwoTrack.step W.machine x) start as=none →
      emission (TwoTrack.step W.machine x) (W.outputAt x) start as=bits.drop p.val) := by
  induction as generalizing p with
  | nil =>
    dsimp only
    have hp := p.isLt
    have hno : ¬bits.length+1-p.val≤0 := by omega
    simp [P11.FixedTyping.LabelledGraph.read,bankAt,hno]
  | cons a as ih =>
    let W := literalSourceWriter bits
    dsimp only
    by_cases hp : p.val<bits.length
    · let q : Fin (bits.length+1) := ⟨p.val+1,by omega⟩
      have hNext := literal_step_next bits x i b t hp a
      have hEmit : W.outputAt x (bankAt p i b t) a=some bits[p.val] := by
        simp [W,literalSourceWriter,SourceWriter.outputAt,bankAt,List.getElem?_eq_getElem hp]
      have h := ih q
      dsimp only at h
      rw [read_cons,hNext]
      refine ⟨h.1.trans ?_,?_⟩
      · change _ - (p.val+1) ≤ as.length ↔ _ - p.val ≤ (a::as).length
        simp only [List.length_cons]
        omega
      · intro hR
        change (W.outputAt x (bankAt p i b t) a).toList ++
          emission (TwoTrack.step W.machine x) (W.outputAt x)
            (TwoTrack.step W.machine x (bankAt p i b t) a) as=_
        rw [hEmit,hNext,h.2 hR,List.drop_eq_getElem_cons hp]
        rfl
    · have hNext := literal_step_accept bits x i b t hp a
      have hEmit : W.outputAt x (bankAt p i b t) a=none := by
        simp [W,literalSourceWriter,SourceWriter.outputAt,bankAt,List.getElem?_eq_none_iff.mpr
          (Nat.le_of_not_gt hp)]
      have he : bits.length+1-p.val=1 := by have := p.isLt; omega
      rw [read_cons,hNext,literal_virtual_accept_absorbs,he]
      refine ⟨by simp,fun _ => ?_⟩
      change (W.outputAt x (bankAt p i b t) a).toList ++
        emission (TwoTrack.step W.machine x) (W.outputAt x)
          (TwoTrack.step W.machine x (bankAt p i b t) a) as=_
      rw [hNext,hEmit,literal_output_stops]
      simp [List.drop_eq_nil_of_le (Nat.le_of_not_gt hp)]

theorem literal_writer_accepts_exact (bits : List Bool) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (out : List Bool) :
    let W := compileWriter (literalSourceWriter bits)
    let start := encode (bankAt 0 i b t : Config (bits.length+1) N)
    (∃ as, read (unboundedStep W.machine x) start as=none ∧
      emission (unboundedStep W.machine x) (W.outputAt x) start as=out) ↔ out=bits := by
  dsimp only
  rw [binary_output_accepts_iff]
  constructor
  · rintro ⟨as,hR,hOut⟩
    exact hOut.symm.trans ((literal_virtual_output bits x i b t 0 as).2 hR)
  · intro h
    subst out
    let as := List.replicate (bits.length+1) (0 : Fin 1)
    have he := literal_virtual_output bits x i b t 0 as
    have hR := he.1.mpr (by simp [as])
    exact ⟨as,hR,he.2 hR⟩

theorem literal_virtual_trace (bits : List Bool) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (p : Fin (bits.length+1)) (as : List (Fin 1)) :
    BoundedTrace (literalSourceWriter bits).machine x b (bankAt p i b t) as := by
  have hNone (cs : List (Fin 1)) :
      BoundedTrace (literalSourceWriter bits).machine x b none cs := by
    induction cs with
    | nil => exact .nil (Nat.zero_le _)
    | cons c cs ih => exact .cons (Nat.zero_le _) ih
  induction as generalizing p with
  | nil => exact .nil le_rfl
  | cons a as ih =>
    refine .cons le_rfl ?_
    by_cases hp : p.val<bits.length
    · rw [literal_step_next bits x i b t hp a]
      exact ih _
    · rw [literal_step_accept bits x i b t hp a]
      exact hNone as

theorem literal_writer_bounded_witness (bits : List Bool) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) :
    let W := compileWriter (literalSourceWriter bits)
    let start := encode (bankAt 0 i b t : Config (bits.length+1) N)
    ∃ as, as.length=4*(bits.length+1) ∧
      Within W.machine x (2*b+1) start as ∧
      read (unboundedStep W.machine x) start as=none ∧
      emission (unboundedStep W.machine x) (W.outputAt x) start as=bits := by
  let U := literalSourceWriter bits
  let p : Config (bits.length+1) N := bankAt 0 i b t
  let bs := List.replicate (bits.length+1) (0 : Fin 1)
  have hProof := literal_virtual_output bits x i b t 0 bs
  have hAcc := hProof.1.mpr (by simp [bs])
  have hT := literal_virtual_trace bits x i b t 0 bs
  refine ⟨TwoTrack.expand bs,?_,hT.expand,?_,(emit_expand U x p bs).trans (hProof.2 hAcc)⟩
  · simp [bs,TwoTrack.Counter.expand_length]
  · change read (unboundedStep (compile U.machine) x) (encode p) (TwoTrack.expand bs)=none
    rw [read_expand,hAcc]
    rfl

private def fallbackAction : Fin 1→Fin 1→Fin 1 := fun _ _ => 0
private def fallbackFinal : Fin 1→Bool := fun _ => true

def malformedFallbackFooter : TableFooter :=
  tableFooterOf (by decide : 0<fjStates 1) (FleischerJack.table fallbackAction 0 fallbackFinal)

def malformedFallbackBits : List Bool := encodeTableFooter malformedFallbackFooter

theorem malformed_fallback_target_rejects :
    ¬Reach (unboundedStep standardDiagnosticMachine (listInput malformedFallbackBits))
      (unboundedStart standardDiagnosticMachine) none := by
  intro h
  have he := standard_diagnostic_fj_nonempty_alphabet fallbackAction 0 fallbackFinal (by decide)
  exact (he.mp h) ⟨[],rfl⟩

def malformedFallbackWriter := compileWriter (literalSourceWriter malformedFallbackBits)

theorem malformed_fallback_writer_exact {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (out : List Bool) :
    let W := malformedFallbackWriter
    let start := encode (bankAt 0 i b t : Config (malformedFallbackBits.length+1) N)
    (∃ as, read (unboundedStep W.machine x) start as=none ∧
      emission (unboundedStep W.machine x) (W.outputAt x) start as=out) ↔ out=malformedFallbackBits :=
  literal_writer_accepts_exact _ x i b t out

end P13.Diagnostics.Indexed.PhysicalAdapter
