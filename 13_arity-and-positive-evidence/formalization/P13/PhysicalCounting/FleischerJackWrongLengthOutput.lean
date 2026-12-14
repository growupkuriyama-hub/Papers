import P13.PhysicalCounting.FleischerJackMalformedFallback
import P13.PhysicalCounting.FleischerJackBlankShapeDecision
import P13.PhysicalTerminalWriter

/-! Route a physical negative length verdict to the verified negative
writer, without letting any prefix computation emit. The non-error
branch is an arbitrary caller-supplied writer. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput

def silentSourceWriter {q c : ℕ} (M : Source q c) : SourceWriter q c :=
  ⟨M,fun _ _ _ _ => none⟩

theorem silent_source_emission {q c N : ℕ} (M : Source q c) (x : Fin N→Bool)
    (p : Config q N) (as : List (Fin c)) :
    emission (TwoTrack.step M x) ((silentSourceWriter M).outputAt x) p as=[] := by
  have he (u : Config q N) (a : Fin c) : (silentSourceWriter M).outputAt x u a=none := by
    rcases u with _|(_|⟨_,_,_,_⟩) <;> rfl
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => simp only [emission,he,Option.toList_none,List.nil_append,ih]

theorem linked_writer_accepting_binary {q r c N cap : ℕ} (W : SourceWriter q c) (V : SourceWriter r c)
    (f : Fin q→Bool) (g : Fin q→Fin r) (x : Fin N→Bool)
    {p s : Config q N} {as bs : List (Fin c)} (a : Fin c)
    (he : FirstExit W.machine x f p as s)
    (hB : BoundedTrace W.machine x cap p as)
    (hTail : read (TwoTrack.step V.machine x) (resumeConfig g s) bs=none)
    (hTailB : BoundedTrace V.machine x cap (resumeConfig g s) bs) :
    let U := linkWriter W V f g
    let M := compileWriter U
    let start := encode (mapConfig (leftPC (r:=r)) p)
    let cs := TwoTrack.expand (as++a::bs)
    Within M.machine x (2*cap+1) start cs ∧
      read (unboundedStep M.machine x) start cs=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start cs=
        emission (TwoTrack.step W.machine x) (W.outputAt x) p as++
        emission (TwoTrack.step V.machine x) (V.outputAt x) (resumeConfig g s) bs := by
  let U := linkWriter W V f g
  have hPrefix := he.before.link_trace W.machine V.machine f g x hB
  have hSecond := (link_second_trace_iff W.machine V.machine f g x _ _).mpr hTailB
  have hCap : head (mapConfig (leftPC (r:=r)) s)≤cap := by
    simpa only [head_mapConfig,resumeConfig] using hTailB.initial_head_le
  have hBoth : BoundedTrace U.machine x cap (mapConfig leftPC p) (as++a::bs) := by
    apply hPrefix.append
    rw [link_first_replay W.machine V.machine f g x he]
    apply BoundedTrace.cons hCap
    rw [link_switch W.machine V.machine f g x s a he.at_end]
    exact hSecond
  have hA : read (TwoTrack.step U.machine x) (mapConfig leftPC p) (as++a::bs)=none := by
    change read (TwoTrack.step (link W.machine V.machine f g) x) (mapConfig leftPC p) _=none
    rw [read_append,link_first_replay W.machine V.machine f g x he,read_cons,
      link_switch W.machine V.machine f g x s a he.at_end,
      link_second_replay W.machine V.machine f g x,hTail]
    rfl
  refine ⟨hBoth.expand,?_,(emit_expand U x _ _).trans (linked_emission W V f g x he a bs)⟩
  change read (unboundedStep (compile U.machine) x) (encode (mapConfig leftPC p)) _=none
  rw [read_expand,hA]
  rfl

def rawNegativeWriter := literalSourceWriter malformedFallbackBits

def rawLengthWriterBranches {r : ℕ} (K : SourceWriter r 1) :=
  linkWriter K rawNegativeWriter (fun _ => false) (fun _ => rawNegativeWriter.machine.initial)

def rawLengthWriterResume {r : ℕ} (K : SourceWriter r 1)
    (p : Fin (virtualControls blankSourceLengthDecision)) : Fin (r+(malformedFallbackBits.length+1)) :=
  if blankSourceLengthBad p then
    rightPC rawNegativeWriter.machine.initial
  else leftPC K.machine.initial

def rawLengthWriter {r : ℕ} (K : SourceWriter r 1) :=
  linkWriter (silentSourceWriter blankSourceLengthDecision) (rawLengthWriterBranches K)
    blankSourceLengthExit (rawLengthWriterResume K)

set_option maxHeartbeats 1200000 in
theorem malformed_length_writes_fallback {r : ℕ} (K : SourceWriter r 1)
    {raw : List Bool} {B : DfaSourceFields} (hp : parseSourceFields raw=some B)
    (hWrong : B.table.payload.length≠B.table.states*(B.table.alphabet*B.table.bits)+B.table.states) :
    let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
    let x := listInput raw
    let M := compileWriter (rawLengthWriter K)
    let start := unboundedStart M.machine
    (∃ as, Within M.machine x (2*cap+1) start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=malformedFallbackBits) := by
  let cap := 128+128*diagnosticRegisterWidth (Length.width raw.length)
  let x := listInput raw
  let A := silentSourceWriter blankSourceLengthDecision
  let V := rawLengthWriterBranches K
  let F := rawNegativeWriter
  let M := compileWriter (rawLengthWriter K)
  obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hB⟩ :=
    blank_source_length_decision_first hp
  have hBad : bad=true := by
    cases bad
    · exact (hWrong (hOK.mp rfl)).elim
    · rfl
  have hP : blankSourceLengthBad p=true := hFlag.trans hBad
  let q := bankAt F.machine.initial j diagnosticOrigin t
  let s := bankAt p j diagnosticOrigin t
  have hGo : resumeConfig (rawLengthWriterResume K) s=mapConfig rightPC q := by
    simp [rawLengthWriterResume,s,q,bankAt,mapConfig,resumeConfig,hP,F]
  let bs := List.replicate (malformedFallbackBits.length+1) (0 : Fin 1)
  have hVirt := literal_virtual_output malformedFallbackBits x j diagnosticOrigin t 0 bs
  have hAccept : read (TwoTrack.step F.machine x) q bs=none := hVirt.1.mpr (by simp [bs])
  have hTrace := literal_virtual_trace malformedFallbackBits x j diagnosticOrigin t 0 bs
  have hc : diagnosticOrigin≤cap := by unfold cap diagnosticOrigin; omega
  have hB' : BoundedTrace V.machine x cap (resumeConfig (rawLengthWriterResume K) s) bs := by
    rw [hGo]
    exact (link_second_trace_iff K.machine F.machine (fun _ => false)
      (fun _ => F.machine.initial) x _ _).mpr (hTrace.mono hc)
  have hAcc : read (TwoTrack.step V.machine x) (resumeConfig (rawLengthWriterResume K) s) bs=none := by
    rw [hGo]
    exact (link_second_replay K.machine F.machine (fun _ => false) (fun _ => F.machine.initial) x q bs).trans
      (show mapConfig rightPC (read (TwoTrack.step F.machine x) q bs)=none from by rw [hAccept]; rfl)
  obtain ⟨hWithin,hRead,hOut⟩ :=
    linked_writer_accepting_binary A V blankSourceLengthExit (rawLengthWriterResume K) x (0 : Fin 1)
      hE hB hAcc hB'
  have hWord : emission (TwoTrack.step V.machine x) (V.outputAt x)
      (resumeConfig (rawLengthWriterResume K) s) bs=malformedFallbackBits := by
    rw [hGo]
    exact (right_emission K F (fun _ => false) (fun _ => F.machine.initial) x q bs).trans (hVirt.2 hAccept)
  change _ = emission (TwoTrack.step blankSourceLengthDecision x)
    ((silentSourceWriter blankSourceLengthDecision).outputAt x) (initial A.machine) as++
    emission (TwoTrack.step V.machine x) (V.outputAt x)
      (resumeConfig (rawLengthWriterResume K) s) bs at hOut
  rw [silent_source_emission,hWord,List.nil_append] at hOut
  have hStart : encode (mapConfig leftPC (initial (n:=raw.length) blankSourceLengthDecision))=unboundedStart M.machine :=
    encode_initial (rawLengthWriter K).machine
  rw [hStart] at hWithin hRead hOut
  exact ⟨⟨_,hWithin,hRead,hOut⟩,fun cs he =>
    (deterministic_success_output_unique M x _ cs _ he hRead).trans hOut⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
