import P13.PhysicalCounting.ImplicitGraphRadices
import P13.PhysicalQueryReturn

/-! Starting with a blank binary work tape, allocate the logarithmic
bank from the original input, calculate all source and graph
dimensions, and enter the prepared emission loop. The graph itself
is never materialized. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)
open DiagnosticColumns

def implicitHeaderArity (q start slope slack : ℕ) : BankPhase :=
  (implicitRadices q start slope slack).thenDo (implicitHeader.thenDo graphDimensionBank)

structure ImplicitQueryMetadata (ws : List (Row 128)) (q N k : ℕ) : Prop where
  configurationCount : bankNumbers ws implicitStateCount=P11.Complexity.WorkTape.size q N k
  inputRadix : bankNumbers ws implicitRadixInput=N+2
  workRadix : bankNumbers ws implicitRadixWork=k+1
  tapeRadix : bankNumbers ws implicitRadixTape=2^(k+1)

theorem implicit_header_arity_first {q c N : ℕ} (M : Program q c) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (slope slack h : ℕ) (hq : q≤2^h)
    (hLen : ws.length=implicitAllocWidth slope slack h N)
    (h0 : bankNumbers ws initZero=0) (hN : bankNumbers ws 0=N)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let k := logarithmicCut slope slack N
    let n := width q N k
    let s := (dagFirst (n:=N) (k:=k) M).val
    ∃ u out, GraphBankRun (implicitHeaderArity q M.initial.val slope slack) x i b ws.length t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      GraphPayloadBank out n s 0 ∧ ImplicitQueryMetadata out q N k := by
  let k := logarithmicCut slope slack N
  let n := width q N k
  let s := (dagFirst (n:=N) (k:=k) M).val
  obtain ⟨hWidth,hPayload,hInput,hWork,hBits,hQ⟩ := implicit_allocate_fits q N slope slack h hq
  have hStart := M.initial.isLt.trans hQ
  have hSlope := implicit_alloc_slope_fits slope slack h N
  have hn : 0<n := Nat.zero_lt_of_lt (dagFirst (n:=N) (k:=k) M).isLt
  obtain ⟨tA,a,hA,hRA,hLenA,hLA,hUA,hZA,hIA,hJA,hPA,hQA,hSA⟩ :=
    implicit_radices_first x i b t ws q M.initial.val slope slack h0 hN
      (by rwa [hLen]) (by rwa [hLen]) (by rwa [hLen]) (by rwa [hLen])
      (by rwa [hLen]) (by rwa [hLen]) hL hRows hR
  have hFit : n<2^a.length := by
    have hle : n≤graphDfaBits n := by
      unfold graphDfaBits
      omega
    rw [hLenA,hLen]
    exact hle.trans_lt hPayload
  obtain ⟨tB,c,bs,pB,hRB,hLenB,hLB,hUB,hHeader,hEB,hBB⟩ :=
    implicit_header_first (k:=k) M x i b tA a hZA hIA hJA hPA hQA hSA hFit hLA hRA (by rwa [hLenA])
  rw [hLenA] at hUB hBB
  have runB : GraphBankRun implicitHeader x i b ws.length tA tB := ⟨bs,pB,hEB,hBB⟩
  have hc := hLenB.trans hLenA
  obtain ⟨u,out,cs,pC,hRO,hLenC,hLO,hUO,hFC,hFA,hFW,hFOne,hRS,hTC,hPC,hKeep,hEC,hBC⟩ :=
    graph_dimension_first x i b tB c n hn hHeader.stateCount hHeader.zero
      (by rwa [hc,hLen]) (by rwa [hc,hLen]) hLB hRB (by rwa [hc])
  rw [hc] at hUO hBC
  have runC : GraphBankRun graphDimensionBank x i b ws.length tB u := ⟨cs,pC,hEC,hBC⟩
  have payload : GraphPayloadBank out n s 0 :=
    ⟨(hKeep _ (by decide)).trans hHeader.stateCount,(hKeep _ (by decide)).trans hHeader.alphabet,
      (hKeep _ (by decide)).trans hHeader.inputWidth,(hKeep _ (by decide)).trans hHeader.start,
      (hKeep _ (by decide)).trans hHeader.zero,hFOne,hFC,hFA,hFW,hRS,hTC,hPC,
      (hKeep _ (by decide)).trans hHeader.ordinal⟩
  have meta : ImplicitQueryMetadata out q N k :=
    ⟨(hKeep _ (by decide)).trans hHeader.divisor,(hKeep _ (by decide)).trans hHeader.inputRadix,
      (hKeep _ (by decide)).trans hHeader.workRadix,(hKeep _ (by decide)).trans hHeader.tapeRadix⟩
  exact ⟨u,out,hA.thenDo (runB.thenDo runC),hRO,hLenC.trans hc,hLO,hUO,payload,meta⟩

def graphBootPrefix {a : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase) :=
  link R B.source stop (fun _ => B.source.initial)

def graphBoot {a : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase) :=
  link (graphBootPrefix R stop B) normalizeQueryHeads (secondExit B.exit)
    (fun _ => normalizeQueryHeads.initial)

def GraphBootTrace {a N : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase)
    (x : Fin N→Bool) (b W : ℕ) (u : ℕ→Symbol) : Prop :=
  let A := graphBoot R stop B
  ∃ as, FirstExit A x (secondExit queryHeadsExit) (TwoTrack.initial A) as
      (mapConfig rightPC (mapConfig rightPC (advanceAt (Fin.last 1) 0 (b+1) u))) ∧
    BoundedTrace A x (b+1+128*W) (TwoTrack.initial A) as

theorem graph_boot_trace {a N : ℕ} (R : Source a 1) (stop : Fin a→Bool) (B : BankPhase)
    (x : Fin N→Bool) (i : Fin (N+2)) (b W : ℕ) (t u : ℕ→Symbol)
    (p : Fin a) (as : List (Fin 1))
    (hE : FirstExit R x stop (TwoTrack.initial R) as (bankAt p i b t))
    (hS : BoundedTrace R x (b+1+128*W) (TwoTrack.initial R) as)
    (hRun : GraphBankRun B x i b W t u) :
    GraphBootTrace R stop B x b W u := by
  obtain ⟨bs,pB,hEB,hSB⟩ := hRun
  have hMid : resumeConfig (fun (_ : Fin a) => B.source.initial) (bankAt p i b t)=
      bankAt B.source.initial i b t := rfl
  have hH := linked_first_exit R B.source stop B.exit (fun _ => B.source.initial)
    x (0 : Fin 1) hE (hMid.symm ▸ hEB)
  obtain ⟨hHS,_⟩ := hE.chain_bounded R B.source stop (fun _ => B.source.initial)
    x (0 : Fin 1) hS (hMid.symm ▸ hSB)
  obtain ⟨cs,_,hCS,hCE⟩ := query_heads_return x i b u (cap:=b+1+128*W) (by omega)
  let g := fun (_ : Fin (a+B.controls)) => normalizeQueryHeads.initial
  have hTail : resumeConfig g (mapConfig rightPC (bankAt pB i b u)) =
    mapConfig leftPC (Counter.rewindConfig 0 i b u) := rfl
  have hAll := linked_first_exit (graphBootPrefix R stop B) normalizeQueryHeads (secondExit B.exit)
    queryHeadsExit g x (0 : Fin 1) hH (hTail.symm ▸ hCE)
  obtain ⟨hAllB,_⟩ := hH.chain_bounded (graphBootPrefix R stop B) normalizeQueryHeads (secondExit B.exit)
    g x (0 : Fin 1) hHS (hTail.symm ▸ hCS)
  exact ⟨_,hAll,hAllB⟩

def blankImplicitPrepare (q start slope slack h : ℕ) :=
  graphBoot (blankImplicitBank slope slack h) (blankImplicitExit slope slack h)
    (implicitHeaderArity q start slope slack)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem blank_implicit_prepare_first {q c N : ℕ} (M : Program q c) (x : Fin N→Bool)
    (slope slack h : ℕ) (hq : q≤2^h) :
    let k := logarithmicCut slope slack N
    let W := implicitAllocWidth slope slack h N
    let cap := 128+128*W
    ∃ u out, Rows u 128 out ∧ out.length=W ∧ u diagnosticOrigin=marker ∧ u cap=marker ∧
      GraphPayloadBank out (width q N k) (dagFirst (n:=N) (k:=k) M).val 0 ∧
      ImplicitQueryMetadata out q N k ∧
      GraphBootTrace (blankImplicitBank slope slack h) (blankImplicitExit slope slack h)
        (implicitHeaderArity q M.initial.val slope slack) x diagnosticOrigin W u := by
  let W := implicitAllocWidth slope slack h N
  let i : Fin (N+2) := ⟨N+1,by omega⟩
  let b := diagnosticOrigin
  obtain ⟨t,ws,as,hLen,hRows,hL,hR,hBank,_,_,_,_,_,_,_,hEA,hBA⟩ :=
    blank_implicit_bank_first M x slope slack h hq
  have hz : bankNumbers ws initZero=0 := by
    simpa only [show initZero.val≠0 by decide,if_false] using hBank initZero
  have hInput : bankNumbers ws 0=N := by simpa only [Fin.val_zero,if_true] using hBank 0
  obtain ⟨u,out,hRun,hData,hLenO,hLeft,hRight,hPayload,hMeta⟩ :=
    implicit_header_arity_first M x i b t ws slope slack h hq hLen hz hInput hL hRows (by rwa [hLen])
  rw [hLen] at hRight hRun
  exact ⟨u,out,hData,hLenO.trans hLen,hLeft,hRight,hPayload,hMeta,
    graph_boot_trace (blankImplicitBank slope slack h) (blankImplicitExit slope slack h)
      (implicitHeaderArity q M.initial.val slope slack) x i b W t u _ as hEA hBA hRun⟩

end P13.Diagnostics.ReachabilityDFA
