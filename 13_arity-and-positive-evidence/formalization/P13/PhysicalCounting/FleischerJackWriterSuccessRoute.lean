import P13.PhysicalCounting.FleischerJackWrongWidthOutput

/-! The other arm of the physical verdict router. It preserves the
selected writer's exact output on the same live configuration, and
does not enter or emit from the unused fallback. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open DiagnosticColumns
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput

private theorem no_switch_left_emit {q r N : ℕ} (A : SourceWriter q 1) (V : SourceWriter r 1)
    (x : Fin N→Bool) (p : Config q N) (a : Fin 1) :
    (linkWriter A V (fun _ => false) (fun _ => V.machine.initial)).outputAt x
      (mapConfig leftPC p) a=A.outputAt x p a := by
  rcases p with _|(_|⟨s,i,b,t⟩)
  · rfl
  · rfl
  simp [linkWriter,SourceWriter.outputAt,mapConfig,leftPC]

theorem no_switch_writer_replay {q r N cap : ℕ} (A : SourceWriter q 1) (V : SourceWriter r 1)
    (x : Fin N→Bool) {p : Config q N} {as : List (Fin 1)}
    (hB : BoundedTrace A.machine x cap p as) :
    let U := linkWriter A V (fun _ => false) (fun _ => V.machine.initial)
    BoundedTrace U.machine x cap (mapConfig leftPC p) as ∧
      read (TwoTrack.step U.machine x) (mapConfig leftPC p) as=
        mapConfig leftPC (read (TwoTrack.step A.machine x) p as) ∧
      emission (TwoTrack.step U.machine x) (U.outputAt x) (mapConfig leftPC p) as=
        emission (TwoTrack.step A.machine x) (A.outputAt x) p as := by
  let U := linkWriter A V (fun _ => false) (fun _ => V.machine.initial)
  induction hB with
  | nil h => exact ⟨.nil (by simpa only [head_mapConfig] using h),rfl,rfl⟩
  | @cons p a as hp _ ih =>
    have hNo : atExit (fun _ => false) p=false := by rcases p with _|(_|⟨_,_,_,_⟩) <;> rfl
    have hs : TwoTrack.step U.machine x (mapConfig leftPC p) a=
      mapConfig leftPC (TwoTrack.step A.machine x p a) :=
      link_first_step A.machine V.machine (fun _ => false) (fun _ => V.machine.initial) x p a hNo
    refine ⟨.cons (by simpa only [head_mapConfig] using hp) (by rw [hs]; exact ih.1),?_,?_⟩
    · rw [read_cons,read_cons,hs]
      exact ih.2.1
    · simp only [emission,no_switch_left_emit]
      change (A.outputAt x p a).toList ++ emission (TwoTrack.step U.machine x) (U.outputAt x)
        (TwoTrack.step U.machine x (mapConfig leftPC p) a) as =
        (A.outputAt x p a).toList ++ emission (TwoTrack.step A.machine x) (A.outputAt x)
          (TwoTrack.step A.machine x p a) as
      rw [hs,ih.2.2]

theorem fallback_verdict_good_trace {q r N cap : ℕ} (A : Source q 1) (stop bad : Fin q→Bool)
    (K : SourceWriter r 1) (x : Fin N→Bool) {start : Config q N}
    {pc : Fin q} {i : Fin (N+2)} {b : ℕ} {t : ℕ→Symbol} {as bs : List (Fin 1)}
    {out : List Bool}
    (hE : FirstExit A x stop start as (bankAt pc i b t))
    (hB : BoundedTrace A x cap start as) (hGood : bad pc=false)
    (hTailB : BoundedTrace K.machine x cap (bankAt K.machine.initial i b t) bs)
    (hTail : read (TwoTrack.step K.machine x) (bankAt K.machine.initial i b t) bs=none)
    (hOut : emission (TwoTrack.step K.machine x) (K.outputAt x)
      (bankAt K.machine.initial i b t) bs=out) :
    let M := compileWriter (fallbackVerdictWriter A stop bad K)
    let p := encode (mapConfig leftPC start)
    (∃ cs, Within M.machine x (2*cap+1) p cs ∧ read (unboundedStep M.machine x) p cs=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) p cs=out) ∧
    (∀ cs, read (unboundedStep M.machine x) p cs=none →
      emission (unboundedStep M.machine x) (M.outputAt x) p cs=out) := by
  let V := rawLengthWriterBranches K
  let W := silentSourceWriter A
  let M := compileWriter (fallbackVerdictWriter A stop bad K)
  let s := bankAt pc i b t
  let k := bankAt K.machine.initial i b t
  have hGo : resumeConfig (fallbackVerdictResume bad K) s=mapConfig leftPC k := by
    simp [fallbackVerdictResume,s,k,bankAt,mapConfig,resumeConfig,hGood]
  have hReplay := no_switch_writer_replay K rawNegativeWriter x hTailB
  have hReadV : read (TwoTrack.step V.machine x) (mapConfig leftPC k) bs=
      mapConfig leftPC (read (TwoTrack.step K.machine x) k bs) := hReplay.2.1
  have hEmitV : emission (TwoTrack.step V.machine x) (V.outputAt x) (mapConfig leftPC k) bs=
      emission (TwoTrack.step K.machine x) (K.outputAt x) k bs := hReplay.2.2
  have hTail' : read (TwoTrack.step V.machine x) (resumeConfig (fallbackVerdictResume bad K) s) bs=none := by
    rw [hGo,hReadV,hTail]
    rfl
  have hTailB' : BoundedTrace V.machine x cap (resumeConfig (fallbackVerdictResume bad K) s) bs := by
    rw [hGo]
    exact hReplay.1
  have hOutput' : emission (TwoTrack.step V.machine x) (V.outputAt x)
      (resumeConfig (fallbackVerdictResume bad K) s) bs=out := by
    rw [hGo,hEmitV,hOut]
  obtain ⟨hBound,hRead,hOutput⟩ :=
    linked_writer_accepting_binary W V stop (fallbackVerdictResume bad K) x (0 : Fin 1) hE hB hTail' hTailB'
  change _ = emission (TwoTrack.step A x) ((silentSourceWriter A).outputAt x) start as++
    emission (TwoTrack.step V.machine x) (V.outputAt x)
      (resumeConfig (fallbackVerdictResume bad K) s) bs at hOutput
  rw [silent_source_emission,hOutput',List.nil_append] at hOutput
  exact ⟨⟨_,hBound,hRead,hOutput⟩,fun cs hc =>
    (deterministic_success_output_unique M x _ cs _ hc hRead).trans hOutput⟩

theorem writer_call_accept_virtual {q N cap D : ℕ} {W : SourceWriter q 1} {x : Fin N→Bool}
    {f : Fin q→Bool} {p u : Config q N} {out : List Bool}
    (h : WriterCall W x f cap D p u out) :
    let U := acceptWriter W f
    let start := mapConfig (leftPC (r:=1)) p
    ∃ as, BoundedTrace U.machine x cap start as ∧ read (TwoTrack.step U.machine x) start as=none ∧
      emission (TwoTrack.step U.machine x) (U.outputAt x) start as=out := by
  let V := acceptSilent 1
  let U := acceptWriter W f
  let next := fun (_ : Fin q) => (0 : Fin 1)
  obtain ⟨as,_,hE,hB,hO⟩ := h.witnessed
  have hS : head u≤cap := by
    simpa only [hE.before.replay] using TwoTrack.CommandLoop.last_head hB
  have hTail : TwoTrack.step V.machine x (resumeConfig next u) 0=none := by
    have ha := hE.at_end
    rcases u with _|(_|⟨pc,i,j,t⟩)
    · contradiction
    · contradiction
    · rfl
  have hBoundV : BoundedTrace V.machine x cap (resumeConfig next u) [0] := by
    refine .cons (by simpa [resumeConfig] using hS) ?_
    rw [hTail]
    exact .nil (Nat.zero_le _)
  obtain ⟨hAll,hRead⟩ := hE.chain_bounded W.machine V.machine f next x 0 hB hBoundV
  have hA : read (TwoTrack.step U.machine x) (mapConfig leftPC p) (as++0::[0])=none := by
    change read (TwoTrack.step (TwoTrack.link W.machine V.machine f next) x) (mapConfig leftPC p) _=_
    rw [hRead,read_cons,read_nil,hTail]
    rfl
  have hWord := linked_emission W V f next x hE (0 : Fin 1) [0]
  rw [hO,silent_emission V x _ _ (fun _ _ _ _ => rfl),List.append_nil] at hWord
  exact ⟨_,hAll,hA,hWord⟩

def shapeRoutedDfaWriter := rawLengthWriter fjHeaderAcceptingWriter

set_option maxHeartbeats 1000000 in
/-- A single actual output stream now covers canonical inputs and,
by the other theorem for the same machine, parsed wrong-length
inputs. The remaining numeric and syntax routes are not implicit
in this canonical-input theorem. -/
theorem canonical_length_route_writes_target {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) (hm : 0<m) :
    let raw := encodeDfaSource d q₀ final
    let x := listInput raw
    let M := compileWriter shapeRoutedDfaWriter
    let start := unboundedStart M.machine
    let cap := preparedCap raw.length
    let F := tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)
    (∃ as, Within M.machine x cap start as ∧
      read (unboundedStep M.machine x) start as=none ∧
      emission (unboundedStep M.machine x) (M.outputAt x) start as=encodeTableFooter F) ∧
    (∀ as, read (unboundedStep M.machine x) start as=none →
      emission (unboundedStep M.machine x) (M.outputAt x) start as=encodeTableFooter F) := by
  let raw := encodeDfaSource d q₀ final
  let x := listInput raw
  let M := compileWriter shapeRoutedDfaWriter
  let B : DfaSourceFields := ⟨dfaSourceFooter d q₀ final,q₀.val⟩
  have hp : parseSourceFields raw=some B := (parse_source_iff raw B).mpr (encode_source_fields_dfa d q₀ final)
  have hv : ValidSourceFields B := valid_raw_dfa_source hm d q₀ final
  obtain ⟨bad,t,ws,as,p,j,hData,hLen,hL,hR,hOK,hFlag,hQ,hW,hM,hN,hStride,hPrefix,hFull,hJ,hKeep,hE,hB⟩ :=
    blank_source_length_decision_first hp
  have hGood : blankSourceLengthBad p=false := hFlag.trans (hOK.mpr hv.2.2.2.1)
  have hZero : bankNumbers ws initZero=0 := hKeep initZero
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  have hOrdinal : bankNumbers ws fjOutputOrdinal=0 := hKeep fjOutputOrdinal
    (by unfold SourceShapeTemp; decide) (by unfold SourceLengthTemp; decide)
    (by decide) (by decide) (by decide) (by decide)
  have hHeader : fjPreparedDfaHeader ws n m q₀.val := ⟨hN,hM,hW,hQ,hZero,hOrdinal⟩
  obtain ⟨u,k,e,hWriter⟩ :=
    fj_header_emitter_first d q₀ final j t ws hData hLen hL (by rwa [hLen]) hHeader
  obtain ⟨bs,hB',hAccept,hWord⟩ := writer_call_accept_virtual hWriter
  have hRoute := fallback_verdict_good_trace blankSourceLengthDecision blankSourceLengthExit
    blankSourceLengthBad fjHeaderAcceptingWriter x hE hB hGood hB' hAccept hWord
  have hStart : encode (mapConfig leftPC (initial (n:=raw.length) blankSourceLengthDecision))=
      unboundedStart M.machine := encode_initial shapeRoutedDfaWriter.machine
  rw [hStart] at hRoute
  exact hRoute

/-- Feed a verified bounded binary child back into the virtual
composition interface without losing its exact output. -/
theorem deterministic_binary_output_to_virtual {q N cap : ℕ} (W : SourceWriter q 1)
    (x : Fin N→Bool) (p : Config q N) (as : List (Fin 1)) (out : List Bool)
    (hB : Within (compileWriter W).machine x (2*cap+1) (encode p) as)
    (hA : read (unboundedStep (compileWriter W).machine x) (encode p) as=none)
    (hOut : emission (unboundedStep (compileWriter W).machine x) ((compileWriter W).outputAt x)
      (encode p) as=out) :
    ∃ bs, BoundedTrace W.machine x cap p bs ∧ read (TwoTrack.step W.machine x) p bs=none ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) p bs=out := by
  obtain ⟨bs,hB',hA'⟩ := (bounded_compile_from_iff W.machine x cap p).mp ⟨as,hB,hA⟩
  have hEx : read (unboundedStep (compileWriter W).machine x) (encode p) (TwoTrack.expand bs)=none := by
    change read (unboundedStep (compile W.machine) x) (encode p) (TwoTrack.expand bs)=none
    rw [read_expand,hA']
    rfl
  have hUn := deterministic_success_output_unique (compileWriter W) x (encode p)
    (TwoTrack.expand bs) as hEx hA
  exact ⟨bs,hB',hA',(emit_expand W x p bs).symm.trans (hUn.trans hOut)⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
