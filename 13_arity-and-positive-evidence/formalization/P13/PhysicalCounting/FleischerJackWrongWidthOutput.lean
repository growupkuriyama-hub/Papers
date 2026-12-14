import P13.PhysicalCounting.FleischerJackPreparedContinuation
import P13.PhysicalCounting.FleischerJackSourceWidthGate
import P13.PhysicalCounting.DiagnosticCellGate

/-! An actual negative width verdict now admits the same write-only
fallback as the length verdict. The dispatch can be reused with any
non-emitting physical test that returns a Boolean control. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def fallbackVerdictResume {q r : ℕ} (bad : Fin q→Bool) (K : SourceWriter r 1) (p : Fin q) :
    Fin (r+(malformedFallbackBits.length+1)) :=
  if bad p then rightPC rawNegativeWriter.machine.initial else leftPC K.machine.initial

def fallbackVerdictWriter {q r : ℕ} (A : Source q 1) (stop bad : Fin q→Bool) (K : SourceWriter r 1) :=
  linkWriter (silentSourceWriter A) (rawLengthWriterBranches K) stop (fallbackVerdictResume bad K)

theorem fallback_verdict_bad_trace {q r N cap : ℕ} (A : Source q 1) (stop bad : Fin q→Bool)
    (K : SourceWriter r 1) (x : Fin N→Bool) {start : Config q N}
    {pc : Fin q} {i : Fin (N+2)} {b : ℕ} {t : ℕ→Symbol} {as : List (Fin 1)}
    (hE : FirstExit A x stop start as (bankAt pc i b t))
    (hB : BoundedTrace A x cap start as) (hb : b≤cap) (hBad : bad pc=true) :
    let M := compileWriter (fallbackVerdictWriter A stop bad K)
    let p := encode (mapConfig leftPC start)
    (∃ bs, Within M.machine x (2*cap+1) p bs ∧ read (unboundedStep M.machine x) p bs=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) p bs=malformedFallbackBits) ∧
    (∀ bs, read (unboundedStep M.machine x) p bs=none →
      emission (unboundedStep M.machine x) (M.outputAt x) p bs=malformedFallbackBits) := by
  let D := silentSourceWriter A
  let V := rawLengthWriterBranches K
  let F := rawNegativeWriter
  let M := compileWriter (fallbackVerdictWriter A stop bad K)
  let q := bankAt F.machine.initial i b t
  let s := bankAt pc i b t
  have hGo : resumeConfig (fallbackVerdictResume bad K) s=mapConfig rightPC q := by
    simp [fallbackVerdictResume,s,q,bankAt,mapConfig,resumeConfig,hBad,F]
  let bs := List.replicate (malformedFallbackBits.length+1) (0 : Fin 1)
  have hVirt := literal_virtual_output malformedFallbackBits x i b t 0 bs
  have hAccept : read (TwoTrack.step F.machine x) q bs=none := hVirt.1.mpr (by simp [bs])
  have hTrace := literal_virtual_trace malformedFallbackBits x i b t 0 bs
  have hB' : BoundedTrace V.machine x cap (resumeConfig (fallbackVerdictResume bad K) s) bs := by
    rw [hGo]
    exact (link_second_trace_iff K.machine F.machine (fun _ => false)
      (fun _ => F.machine.initial) x _ _).mpr (hTrace.mono hb)
  have hAcc : read (TwoTrack.step V.machine x) (resumeConfig (fallbackVerdictResume bad K) s) bs=none := by
    rw [hGo]
    exact (link_second_replay K.machine F.machine (fun _ => false) (fun _ => F.machine.initial) x q bs).trans
      (show mapConfig rightPC (read (TwoTrack.step F.machine x) q bs)=none from by rw [hAccept]; rfl)
  obtain ⟨hWithin,hRead,hOut⟩ :=
    linked_writer_accepting_binary D V stop (fallbackVerdictResume bad K) x (0 : Fin 1) hE hB hAcc hB'
  have hWord : emission (TwoTrack.step V.machine x) (V.outputAt x)
      (resumeConfig (fallbackVerdictResume bad K) s) bs=malformedFallbackBits := by
    rw [hGo]
    exact (right_emission K F (fun _ => false) (fun _ => F.machine.initial) x q bs).trans (hVirt.2 hAccept)
  change _ = emission (TwoTrack.step A x) ((silentSourceWriter A).outputAt x) start as++
    emission (TwoTrack.step V.machine x) (V.outputAt x)
      (resumeConfig (fallbackVerdictResume bad K) s) bs at hOut
  rw [silent_source_emission,hWord,List.nil_append] at hOut
  exact ⟨⟨_,hWithin,hRead,hOut⟩,fun cs he =>
    (deterministic_success_output_unique M x _ cs _ he hRead).trans hOut⟩

def sourceWidthDecision := sourceCanonicalWidth.thenDo
  ⟨_,alignedCompare initW widthLo,alignedCompareExit⟩

def sourceWidthDecisionBad (p : Fin sourceWidthDecision.controls) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => true
  | .inr q => alignedCompareBad q

def sourceWidthOutput {r : ℕ} (K : SourceWriter r 1) :=
  fallbackVerdictWriter sourceWidthDecision.source sourceWidthDecision.exit sourceWidthDecisionBad K

theorem malformed_width_writes_fallback {r N : ℕ} (K : SourceWriter r 1) (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0) (hn : 0<bankNumbers ws initN)
    (hFit : Length.width (bankNumbers ws initN-1)<ws.length)
    (hWrong : bankNumbers ws initW≠tableBitWidth (bankNumbers ws initN)) :
    let cap := b+1+128*ws.length
    let U := sourceWidthOutput K
    let M := compileWriter U
    let start := encode (bankAt U.machine.initial i b t)
    (∃ as, Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) := by
  let A := sourceCanonicalWidth
  let D := alignedCompare initW widthLo
  let f : Fin A.controls→Fin (virtualControls D) := fun _ => D.initial
  obtain ⟨u,us,as,p,hData,hLen,hL,hR,hVal,hKeep,hE,hB⟩ :=
    source_canonical_width_first x i b t ws hl hRows hr hz hn hFit
  obtain ⟨bad,v,bs,q,_,_,_,hEq,hFlag,hExit,hTrace⟩ :=
    aligned_compare_first initW widthLo x i b u us hL hData (by rwa [hLen])
  change (bad=false ↔ bankNumbers us initW=bankNumbers us widthLo) at hEq
  rw [hVal,hKeep initW (by unfold SourceWidthTemp; decide)] at hEq
  have hBad : bad=true := by
    cases bad
    · exact (hWrong (hEq.mp rfl)).elim
    · rfl
  have hEntry : resumeConfig f (bankAt p i b u)=bankAt D.initial i b u := rfl
  rw [hLen] at hTrace
  have hAll := linked_first_exit A.source D A.exit alignedCompareExit f x (0 : Fin 1)
    hE (hEntry.symm ▸ hExit)
  obtain ⟨hAllB,_⟩ := hE.chain_bounded A.source D A.exit f x (0 : Fin 1) hB (hEntry.symm ▸ hTrace)
  have hTag : sourceWidthDecisionBad (rightPC q)=true := by
    simpa [sourceWidthDecisionBad,rightPC] using hFlag.trans hBad
  exact fallback_verdict_bad_trace sourceWidthDecision.source sourceWidthDecision.exit sourceWidthDecisionBad
    K x hAll hAllB (by omega) hTag

def sourceRangeCheck {C : ℕ} (sizeCol candidate scratch : Fin C) :=
  let D := drive (vertexDriver sizeCol candidate scratch)
  link (fixedAdvance 1) D (advanceExit (C:=1)) (fun _ => D.initial)

def sourceRangeExit {C : ℕ} : Fin (2+4*Wide.size C)→Bool := secondExit (nodeExit vertexStop)

def sourceRangeBad {C : ℕ} (p : Fin (2+4*Wide.size C)) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => true
  | .inr q => !vertexFlag q

def sourceRangeOutput {C r : ℕ} (sizeCol candidate scratch : Fin C) (K : SourceWriter r 1) :=
  fallbackVerdictWriter (sourceRangeCheck sizeCol candidate scratch) sourceRangeExit sourceRangeBad K

/-- Use the same physical gate for start < states and zero < alphabet.
The selected failure branch returns a real fixed target, not a silent
rejection before it writes anything. -/
theorem malformed_range_writes_fallback {C r N : ℕ}
    (sizeCol candidate scratch : Fin C) (hDistinct : sizeCol≠scratch)
    (K : SourceWriter r 1) (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker)
    (hWrong : ¬value (column candidate ws)<value (column sizeCol ws)) :
    let cap := b+1+C*ws.length
    let U := sourceRangeOutput sizeCol candidate scratch K
    let M := compileWriter U
    let start := encode (bankAt U.machine.initial i b t)
    (∃ as, Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) := by
  let D := vertexDriver sizeCol candidate scratch
  let ok := decide (value (column candidate ws)<value (column sizeCol ws))
  let p := drivePC (C:=C) (vertexResult ok)
    ((Wide.codec C).symm (ready ((D.cmd (vertexResult ok)).src) ((D.cmd (vertexResult ok)).flag)))
  let f : Fin 2→Fin (4*Wide.size C) := fun _ => (drive D).initial
  obtain ⟨hGo,hGoB⟩ := fixed_advance_replay (C:=1) x i b 1 t 0 (by decide)
  obtain ⟨bs,u,_,hTrace,hExit,_,_⟩ :=
    vertex_range_first_exit sizeCol candidate scratch hDistinct x i b t ws hl hRows hr
  have hExit' : FirstExit (drive D) x (nodeExit vertexStop) (driveStart D 0 i (b+1) t)
      bs (bankAt p i (b+1) u) := hExit
  have hEntry : resumeConfig f (advanceAt (Fin.last 1) i (b+1) t)=driveStart D 0 i (b+1) t := rfl
  have hb : b+1≤b+1+C*ws.length := Nat.le_add_right ..
  have hAll := linked_first_exit (fixedAdvance 1) (drive D) (advanceExit (C:=1)) (nodeExit vertexStop)
    f x (0 : Fin 1) hGo (hEntry.symm ▸ hExit')
  obtain ⟨hAllB,_⟩ := hGo.chain_bounded (fixedAdvance 1) (drive D) (advanceExit (C:=1))
    f x (0 : Fin 1) (hGoB.mono hb) (hEntry.symm ▸ hTrace)
  have hFlag (v : Bool) : vertexFlag (drivePC (C:=C) (vertexResult v)
      ((Wide.codec C).symm (ready ((D.cmd (vertexResult v)).src) ((D.cmd (vertexResult v)).flag))))=v := by
    cases v <;> simp [vertexFlag,drivePC,vertexResult]
  have hTag : sourceRangeBad (rightPC p)=true := by
    simp [sourceRangeBad,rightPC,p,hFlag,ok,hWrong]
  exact fallback_verdict_bad_trace (sourceRangeCheck sizeCol candidate scratch) sourceRangeExit sourceRangeBad
    K x hAll hAllB hb hTag

def sourceCellOutput {C r : ℕ} (L : SweepLayout C) (K : SourceWriter r 1) :=
  fallbackVerdictWriter (drive (sweepDriver L)) (nodeExit sweepStop) (fun p => !sweepFlag p) K

theorem malformed_cell_writes_fallback {C r N : ℕ} (L : SweepLayout C) (K : SourceWriter r 1)
    (x : Fin N→Bool) (start count n w : ℕ) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol)
    (ws : List (Row C)) (hPos : i.val=start*w+1) (hEnd : (start+count)*w≤N)
    (hZero : value (column (L.block 0) ws)=0) (hCount : value (column L.remaining ws)=count)
    (hStates : value (column L.states ws)=n) (hWidth : value (column L.width ws)=w)
    (hFit : w<ws.length) (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker)
    (hWrong : ¬CellsFrom x n w start count) :
    let cap := b+1+C*ws.length
    let U := sourceCellOutput L K
    let M := compileWriter U
    let entry := encode (bankAt U.machine.initial i (b+1) t)
    (∃ as, Within M.machine x (2*cap+1) entry as ∧
      read (unboundedStep M.machine x) entry as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) entry as=malformedFallbackBits) ∧
    (∀ as, read (unboundedStep M.machine x) entry as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) entry as=malformedFallbackBits) := by
  let D := sweepDriver L
  obtain ⟨as,u,out,j,p,_,hE,hB,hOK,_,_,_,_,_,_,_⟩ :=
    physical_cell_sweep_first L x start count n w i b t ws hPos hEnd hZero hCount hStates hWidth hFit hL hRows hR
  have hBad : (!sweepFlag p)=true := by
    cases h : sweepFlag p
    · rfl
    · exact (hWrong (hOK.mp h)).elim
  have hE' : FirstExit (drive D) x (nodeExit sweepStop)
      (bankAt (drive D).initial i (b+1) t) as (bankAt p j (b+1) u) := hE
  exact fallback_verdict_bad_trace (drive D) (nodeExit sweepStop) (fun p => !sweepFlag p)
    K x hE' hB (Nat.le_add_right ..) hBad

end P13.Diagnostics.Indexed.PhysicalAdapter
