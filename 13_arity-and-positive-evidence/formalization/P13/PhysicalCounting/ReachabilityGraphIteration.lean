import P13.PhysicalCounting.ReachabilityGraphStreamStep
import P13.PhysicalCounting.MeteredOrdinalPayload
import Mathlib.Data.List.OfFn

namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker)
open DiagnosticColumns

def StableGraphFrame (b width n s idx : ℕ) (t : ℕ→Symbol) : Prop :=
  ∃ ws : List (Row 128), ws.length=width ∧ Rows t (b+1) ws ∧
    t b=marker ∧ t (b+1+128*width)=marker ∧ GraphPayloadBank ws n s idx

/-- Package the first return as a compact proposition, keeping the
controller dimension a parameter rather than comparing two expanded
control tables during every iteration. -/
def GraphStreamCycle {q N : ℕ} (W : SourceWriter q 1) (x : Fin N→Bool)
    (again done : Fin q→Bool) (b width n s lo hi : ℕ) (bit : ℕ→Bool) : Prop :=
  ∀ idx t, lo ≤ idx → idx<hi → StableGraphFrame b width n s idx t →
  ∃ u pc debit, WriterCall W x (fun p => again p || done p) (b+1+128*width) debit
      (alignedAt W.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u) [bit idx] ∧
    again pc=decide (idx+1≠hi) ∧ done pc=decide (idx+1=hi) ∧ StableGraphFrame b width n s (idx+1) u

def GraphStreamResult {q N : ℕ} (W : SourceWriter q 1) (x : Fin N→Bool)
    (again done : Fin q→Bool) (b width n s hi : ℕ) (bit : ℕ→Bool)
    (idx count : ℕ) (t : ℕ→Symbol) : Prop :=
  ∃ u pc debit, WriterCall (loopWriter W again) x done (b+1+128*width) debit
      (alignedAt W.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
      (fjPayloadTail bit idx (count+1)) ∧ StableGraphFrame b width n s hi u

theorem graph_stream_cycle_iterate {q N : ℕ} (W : SourceWriter q 1) (x : Fin N→Bool)
    (again done : Fin q→Bool) (b width n s lo hi : ℕ) (bit : ℕ→Bool)
    (cycle : GraphStreamCycle W x again done b width n s lo hi bit)
    (idx count : ℕ) (t : ℕ→Symbol) (hLo : lo ≤ idx) (hStop : idx+count+1=hi)
    (hFrame : StableGraphFrame b width n s idx t) :
    GraphStreamResult W x again done b width n s hi bit idx count t :=
  ordinal_payload W x again done 0 (b+1) (b+1+128*width) lo hi
    (StableGraphFrame b width n s) bit cycle count idx t hLo hStop hFrame

set_option maxRecDepth 8000 in
theorem prepared_graph_cycle_contract {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target : Fin n) (b width : ℕ)
    (hW : graphDfaWidth n<width) (hFit : (encodeGraph e start target).length<2^width) :
    GraphStreamCycle (graphPayloadCycle mode) (listInput (encodeGraph e start target))
      (graphCycleAgain mode) (graphCycleDone mode) b width n start.val
      (graphLoopStart mode n) (graphLoopStop mode n) (graphDfaDigit e target) := by
  intro idx t hlo hhi hFrame
  obtain ⟨ws,hLen,hRows,hL,hR,hBank⟩ := hFrame
  subst width
  obtain ⟨u,ys,debit,pc,hCall,hAgain,hDone,hData,hLen',hLeft,hRight,hBank'⟩ :=
    graph_payload_cycle_first mode e start target idx b t ws hBank
      ((graph_index_range mode n idx).mpr ⟨hlo,hhi⟩) hW hFit hL hRows hR
  exact ⟨u,pc,debit,hCall,hAgain,hDone,ys,hLen',hData,hLeft,hRight,hBank'⟩

set_option maxRecDepth 8000 in
theorem prepared_graph_stream_contract {n : ℕ} (mode : DfaRecord) (e : Fin n→Fin n→Bool)
    (start target : Fin n) (b width idx count : ℕ) (t : ℕ→Symbol)
    (hLo : graphLoopStart mode n ≤ idx) (hCount : idx+count+1=graphLoopStop mode n)
    (hW : graphDfaWidth n<width) (hFit : (encodeGraph e start target).length<2^width)
    (hFrame : StableGraphFrame b width n start.val idx t) :
    GraphStreamResult (graphPayloadCycle mode) (listInput (encodeGraph e start target))
      (graphCycleAgain mode) (graphCycleDone mode) b width n start.val
      (graphLoopStop mode n) (graphDfaDigit e target) idx count t :=
  graph_stream_cycle_iterate (graphPayloadCycle mode) (listInput (encodeGraph e start target))
    (graphCycleAgain mode) (graphCycleDone mode) b width n start.val
    (graphLoopStart mode n) (graphLoopStop mode n) (graphDfaDigit e target)
    (prepared_graph_cycle_contract mode e start target b width hW hFit)
    idx count t hLo hCount hFrame

end P13.Diagnostics.ReachabilityDFA

namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P13.Diagnostics.Indexed.PhysicalAdapter

theorem link_aligned_words {q r n cap d d' : ℕ}
    (W : SourceWriter q 1) (V : SourceWriter r 1) (f : Fin q→Bool) (g : Fin r→Bool)
    (x : Fin n→Bool) (i : Fin (n+2)) (j : ℕ) (t v u : ℕ→Symbol)
    (p : Fin q) (s : Fin r) (left right : List Bool)
    (h : WriterCall W x f cap d
      (alignedAt W.machine.initial i j t) (alignedAt p i j v) left)
    (k : WriterCall V x g cap d'
      (alignedAt V.machine.initial i j v) (alignedAt s i j u) right) :
    let resume : Fin q→Fin r := fun _ => V.machine.initial
    let U := linkWriter W V f resume
    WriterCall U x (secondExit g) cap (d+d'+1)
      (alignedAt U.machine.initial i j t) (alignedAt (rightPC s) i j u) (left++right) :=
  WriterCall.link (resume := fun _ => V.machine.initial) 0 h k

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput

namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker)
open DiagnosticColumns

def preparedGraphPayload := linkWriter (graphPayloadLoop .transition) (graphPayloadLoop .finalFlag)
  (graphCycleDone .transition) (fun _ => (graphPayloadLoop .finalFlag).machine.initial)
def preparedGraphPayloadExit :
    Fin (virtualControls preparedGraphPayload.machine)→Bool := secondExit (graphCycleDone .finalFlag)

theorem graph_dfa_digit_two_pieces {n : ℕ} (e : Fin n→Fin n→Bool) (target : Fin n) :
    fjPayloadTail (graphDfaDigit e target) 0 (graphDfaCells n) ++
      fjPayloadTail (graphDfaDigit e target) (graphDfaCells n) (n+1) =
      (List.ofFn fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val) := by
  rw [fj_payload_tail_eq,fj_payload_tail_eq]
  unfold graphDfaBits
  conv_rhs => rw [List.ofFn_add]
  simp only [Fin.coe_castAdd,Fin.coe_natAdd,Nat.zero_add]

set_option maxRecDepth 8000 in
theorem prepared_graph_payload_contract {n : ℕ} (e : Fin n→Fin n→Bool)
    (start target : Fin n) (b width : ℕ) (t : ℕ→Symbol)
    (hW : graphDfaWidth n<width) (hFit : (encodeGraph e start target).length<2^width)
    (hFrame : StableGraphFrame b width n start.val 0 t) :
    let x := listInput (encodeGraph e start target)
    ∃ u debit pc, WriterCall preparedGraphPayload x preparedGraphPayloadExit (b+1+128*width) debit
      (alignedAt preparedGraphPayload.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
      (List.ofFn fun j : Fin (graphDfaBits n) => graphDfaDigit e target j.val) ∧
      StableGraphFrame b width n start.val (graphDfaBits n) u := by
  let x := listInput (encodeGraph e start target)
  have hw : 0<graphDfaWidth n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hc : 0<graphDfaCells n :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.zero_lt_of_lt start.isLt) hw)
  have hNum := Nat.sub_add_cancel (show 1≤graphDfaCells n from hc)
  have hPos : 0+(graphDfaCells n-1)+1=graphLoopStop .transition n := by
    rw [Nat.zero_add,hNum]
    rfl
  obtain ⟨v,p,a,hA,hFrameA⟩ :=
    prepared_graph_stream_contract .transition e start target b width 0 (graphDfaCells n-1) t
      (Nat.zero_le _) hPos hW hFit hFrame
  obtain ⟨u,s,d,hB,hFrameB⟩ :=
    prepared_graph_stream_contract .finalFlag e start target b width (graphDfaCells n) n v
      le_rfl rfl hW hFit hFrameA
  rw [hNum] at hA
  have hAll := link_aligned_words (graphPayloadLoop .transition) (graphPayloadLoop .finalFlag)
    (graphCycleDone .transition) (graphCycleDone .finalFlag) x 0 (b+1) t v u p s _ _ hA hB
  rw [graph_dfa_digit_two_pieces] at hAll
  exact ⟨u,a+d+1,rightPC s,hAll,hFrameB⟩

end P13.Diagnostics.ReachabilityDFA
