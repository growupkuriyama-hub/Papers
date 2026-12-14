import P13.PhysicalCounting.ImplicitGraphPayload
import P13.PhysicalCounting.DeterministicWriterDebit
import P13.Proposition92Core
import P13.PhysicalCounting.ImplicitGraphHardnessClosure

/-! The canonical DFA for a standard fixed machine is emitted
straight from the blank tape and original input. The configuration
graph is queried, never written as an intermediate input. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open DiagnosticColumns

def silentGraphBoot {a : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase) :=
  let A := graphBoot R stop B
  (⟨A,fun _ _ _ _ => none⟩ : SourceWriter (virtualControls A) 1)

def withGraphFooter {r : ℕ} (W : SourceWriter r 1) (stop : Fin r→Bool) :=
  linkWriter W graphPreparedFooter stop (fun _ => graphPreparedFooter.machine.initial)

def bootGraphWriter {a r : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase)
    (W : SourceWriter r 1) (finish : Fin r→Bool) :=
  let prep := silentGraphBoot R stop B
  let tail := withGraphFooter W finish
  linkWriter prep tail (secondExit queryHeadsExit) (fun _ => tail.machine.initial)

def bootGraphWriterExit {a r : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase)
    (W : SourceWriter r 1) (finish : Fin r→Bool) :
    Fin (virtualControls (bootGraphWriter R stop B W finish).machine)→Bool :=
  secondExit (secondExit graphPreparedFooterExit)

def BootGraphResult {a r N : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase)
    (W : SourceWriter r 1) (finish : Fin r→Bool) (x : Fin N→Bool) (b width : ℕ) (word : List Bool) : Prop :=
  let A := bootGraphWriter R stop B W finish
  ∃ u pc debit, WriterCall A x (bootGraphWriterExit R stop B W finish) (b+1+128*width) debit
    (TwoTrack.initial A.machine) (alignedAt pc 0 (b+1) u) word

theorem attach_boot_graph_writer {a r N : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase)
    (W : SourceWriter r 1) (finish : Fin r→Bool) (x : Fin N→Bool) (b width : ℕ) (t : ℕ→Symbol) (word : List Bool)
    (pre : GraphBootTrace R stop B x b width t) (later : GraphFooterResult W x finish b width t word) :
    BootGraphResult R stop B W finish x b width word := by
  let A := silentGraphBoot R stop B
  let H := withGraphFooter W finish
  obtain ⟨as,hE,hS⟩ := pre
  let pcA : Fin (virtualControls A.machine) := rightPC (rightPC (Fin.last 1))
  have hStart : WriterCall A x (secondExit queryHeadsExit) (b+1+128*width) as.length
      (TwoTrack.initial A.machine) (alignedAt pcA 0 (b+1) t) [] :=
    ⟨⟨as,le_rfl,hE,hS,silent_emission A x _ as (fun _ _ _ _ => rfl)⟩⟩
  obtain ⟨u,d,pc,hTail⟩ := later
  have hAll := WriterCall.link (resume:=fun _ => H.machine.initial) 0 hStart hTail
  exact ⟨u,rightPC pc,_,by simpa only [List.nil_append] using hAll⟩

def implicitBlankWriter {q c : ℕ} (M : Program q c) (hq : 0<q) (slope slack h : ℕ) :=
  let Q := implicitPhysicalGraphQuery M hq
  bootGraphWriter (blankImplicitBank slope slack h) (blankImplicitExit slope slack h)
    (implicitHeaderArity q M.initial.val slope slack) (queryPreparedGraphPayload Q) (queryPreparedGraphPayloadExit Q)

def implicitBlankWriterExit {q c : ℕ} (M : Program q c) (hq : 0<q) (slope slack h : ℕ) :
    Fin (virtualControls (implicitBlankWriter M hq slope slack h).machine)→Bool :=
  secondExit (secondExit graphPreparedFooterExit)

set_option maxRecDepth 8000 in
theorem implicit_blank_writer_first {q c N : ℕ} (M : Program q c) (x : Fin N→Bool)
    (hq : 0<q) (slope slack h : ℕ) (hSize : q≤2^h) :
    let k := logarithmicCut slope slack N
    let W := implicitAllocWidth slope slack h N
    let Q := implicitPhysicalGraphQuery M hq
    BootGraphResult (blankImplicitBank slope slack h) (blankImplicitExit slope slack h)
      (implicitHeaderArity q M.initial.val slope slack) (queryPreparedGraphPayload Q) (queryPreparedGraphPayloadExit Q)
      x diagnosticOrigin W (encodeDfaSource (step (dagEdge (k:=k) M x)) (live (dagFirst M)) (final (dagLast q N k))) := by
  let k := logarithmicCut slope slack N
  let W := implicitAllocWidth slope slack h N
  obtain ⟨t,ws,hRows,hLen,hL,hR,hPayload,hMeta,hBoot⟩ :=
    blank_implicit_prepare_first M x slope slack h hSize
  have hFrame : ImplicitPayloadFrame q N k diagnosticOrigin W (dagFirst (n:=N) (k:=k) M).val 0 t :=
    ⟨ws,hLen,hRows,hL,hR,hPayload,hMeta⟩
  obtain ⟨hWidth,_,hInput,_,_,_⟩ := implicit_allocate_fits q N slope slack h hSize
  exact attach_boot_graph_writer _ _ _ _ _ x diagnosticOrigin W t _ hBoot
    (implicit_prepared_graph_writer_first M hq x diagnosticOrigin W t hWidth ((show N<N+2 by omega).trans hInput) hFrame)

def implicitStandardWriter {q c : ℕ} (M : Program q c) (hq : 0<q) (slope slack h : ℕ) :=
  compileWriter (acceptWriter (implicitBlankWriter M hq slope slack h) (implicitBlankWriterExit M hq slope slack h))

theorem implicit_graph_writer_space (N slope slack h : ℕ) :
    2*(128+128*implicitAllocWidth slope slack h N)+1 ≤
      (256*implicitAllocScale slope)*inputBits N+
        (257+256*(implicitAllocScale slope+implicitAllocShift slack h)) := by
  have he : Length.width N ≤ inputBits N :=
    Length.width_min ((show N<N+2 by omega).trans_le (inputBits_covers N))
  rw [implicit_alloc_width_formula]
  let A := implicitAllocScale slope
  let B := implicitAllocShift slack h
  have hb := Nat.mul_le_mul_left (256*A) he
  change 2*(128+128*(A*(Length.width N+1)+B))+1≤256*A*inputBits N+(257+256*(A+B))
  calc
    _ = 256*A*Length.width N+(257+256*(A+B)) := by ring
    _ ≤ _ := Nat.add_le_add_right hb _

private theorem blank_writer_standard {r N cap d : ℕ} (F : SourceWriter r 1) (stop : Fin r→Bool)
    (x : Fin N→Bool) (u : Config r N) (out : List Bool)
    (h : WriterCall F x stop cap d (TwoTrack.initial F.machine) u out) :
    let A := compileWriter (acceptWriter F stop)
    let start := unboundedStart A.machine
    (∃ bs, P11.FixedTyping.LabelledGraph.read (unboundedStep A.machine x) start bs=none) ∧
    (∀ bs, Within A.machine x (2*cap+1) start bs) ∧
    (∀ bs, P11.FixedTyping.LabelledGraph.read (unboundedStep A.machine x) start bs=none →
      emission (unboundedStep A.machine x) (A.outputAt x) start bs=out) := by
  obtain ⟨⟨bs,_,_,hAccept,_⟩,hWithin,hUnique⟩ := h.deterministic_accept_small
  have hStart : mapConfig (leftPC (r:=1)) (TwoTrack.initial (n:=N) F.machine)=
    TwoTrack.initial (acceptWriter F stop).machine := rfl
  rw [hStart,encode_initial] at hAccept hWithin hUnique
  exact ⟨⟨bs,hAccept⟩,hWithin,hUnique⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- This is the real implicit configuration-graph compiler in
the nonacceptance direction. No complement closure or deterministic
logspace composition premise is used for this compiler. -/
theorem nonacceptance_to_dfa_emptiness (P : List Bool→Prop) (hP : FixedLogspaceRecognizer P) :
    FixedLogspaceTransducer (fun w => ¬P w) RawEmptyDfa := by
  obtain ⟨q,c,slope,slack,M,hM⟩ := hP
  have hq : 0<q := Nat.zero_lt_of_lt M.initial.isLt
  have hSize : q≤2^q := (show q<2^q from Nat.lt_two_pow_self).le
  let A := implicitStandardWriter M hq slope slack q
  refine ⟨_,256*implicitAllocScale slope,257+256*(implicitAllocScale slope+implicitAllocShift slack q),A,?_⟩
  intro w
  let x := listInput w
  let N := w.length
  let k := logarithmicCut slope slack N
  let W := implicitAllocWidth slope slack q N
  let cap := 128+128*W
  let e := dagEdge (k:=k) M x
  let out := encodeDfaSource (step e) (live (dagFirst M)) (final (dagLast q N k))
  obtain ⟨u,pc,d,hRun⟩ := implicit_blank_writer_first M x hq slope slack q hSize
  let F := implicitBlankWriter M hq slope slack q
  have hRun' : WriterCall F x (implicitBlankWriterExit M hq slope slack q) cap d
      (TwoTrack.initial F.machine) (alignedAt pc 0 128 u) out := hRun
  obtain ⟨hAccept,hWithin,hUnique⟩ := blank_writer_standard F _ x _ out hRun'
  have hVer : RawEmptyDfa out ↔ ¬P w :=
    (raw_bounded_dfa_emptiness (k:=k) M x).trans
      ((not_congr (accepts_iff_unbounded_of_bound M x k (fun as _ => (hM w).1 as))).trans
        (not_congr (hM w).2))
  refine ⟨fun as => (hWithin as).mono (implicit_graph_writer_space N slope slack q),hAccept,?_⟩
  intro as hAccept'
  have hOutput : emission (unboundedStep A.machine x) (A.outputAt x) (unboundedStart A.machine) as=out :=
    hUnique as hAccept'
  change RawEmptyDfa (emission (unboundedStep A.machine x) (A.outputAt x) (unboundedStart A.machine) as) ↔ ¬P w
  rw [hOutput]
  exact hVer

/-- Only the two uses of the standard virtual-input simulation are
still external. The implicit nonacceptance compiler is the physical
program above, not an assumption. -/
theorem proposition_9_2_of_virtual_input
    (preimage : ∀ P Q, FixedLogspaceTransducer P Q → FixedLogspaceRecognizer Q →
      FixedLogspaceRecognizer P)
    (compose : ∀ P Q R, FixedLogspaceTransducer P Q → FixedLogspaceTransducer Q R →
      FixedLogspaceTransducer P R) :
    FixedLogspaceComplete RawPositiveTyping :=
  proposition_9_2_of_nonacceptance_compiler nonacceptance_to_dfa_emptiness preimage compose

end P13.Diagnostics.ReachabilityDFA
