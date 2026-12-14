import P13.PhysicalCounting.VirtualMachineDispatch
import P13.PhysicalCounting.VirtualMachineInstruction

/-! A complete prepared upstream tick. It reads the true binary
writer's state, original input symbol and simulated work bit.
Its finite control applies exactly that writer's local instruction
and emission without putting any output on the composed channel. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)

def replayCursor : CursorColumns := ⟨48,49,50,replayOne,by decide,by decide⟩

theorem LiveBank.saved {q ni k : ℕ} {d : Bool} {ws out : List (Row 128)}
    {s : Fin q} {I : Fin ni} {J : Fin k} {word : Fin (2^k)}
    (h : LiveBank d ws s I J word) (hs : Saved ws out) : LiveBank d out s I J word :=
  ⟨(hs _ (by decide)).trans h.zero,(hs _ (by decide)).trans h.one,
    (hs _ (sim_data_high d 0)).trans h.control,(hs _ (sim_data_high d 1)).trans h.position,
    (hs _ (sim_data_high d 2)).trans h.workHead,(hs _ (sim_data_high d 3)).trans h.workWord,
    (hs _ (sim_data_high d 4)).trans h.inputLimit,(hs _ (sim_data_high d 5)).trans h.workLimit⟩

theorem replay_cursor_saved {ws out : List (Row 128)} (h : Saved ws out) {target : ℕ} {s : Cursor}
    (hC : replayCursor.Reads (bankNumbers ws) target s) :
    replayCursor.Reads (bankNumbers out) target s :=
  ⟨(h _ (by decide)).trans hC.1,(h _ (by decide)).trans hC.2.1,(h _ (by decide)).trans hC.2.2⟩

structure TickKept (j : Fin 128) : Prop where
  high : 44≤j.val
  control : j≠simPC false
  input : j≠simInput false
  work : j≠simHead false
  word : j≠simWord false
  status : j≠simStatus false
  count : j≠replayCursor.count
  latch : j≠replayCursor.latch

def TickFrame (ws out : List (Row 128)) : Prop :=
  ∀ j, TickKept j → bankNumbers out j=bankNumbers ws j

theorem TickFrame.trans {a b c : List (Row 128)} (h : TickFrame a b) (g : TickFrame b c) :
    TickFrame a c := fun j hj => (g j hj).trans (h j hj)

theorem TickFrame.ofSaved {a b : List (Row 128)} (h : Saved a b) : TickFrame a b :=
  fun j hj => h j hj.high

def writerCase {q : ℕ} (V : BinaryWriter q 1) (s : Fin q) (obs : InputSymbol) (old : Bool) :
    AlignedRoutine :=
  (cursorAction replayCursor (V.emit s obs old 0)).thenCall
    (simExecute false (V.machine.action s obs old 0))

def writerAtControl {q : ℕ} (V : BinaryWriter q 1) (s : Fin q) : AlignedRoutine :=
  readRawCall (simInput false) (fun obs => readWorkCall false (writerCase V s obs))

def writerTick {q : ℕ} (V : BinaryWriter q 1) : AlignedRoutine :=
  readControlCall (Nat.zero_lt_of_lt V.machine.initial.isLt) (simPC false) (writerAtControl V)

def tickConfig {q N k : ℕ} (M : Program q 1) (x : Fin N→Bool) : SimState q (N+2) k → SimState q (N+2) k
  | none => none
  | some none => some none
  | some (some (s,I,J,w)) => simApply (M.action s (readInput x I) (w.val.testBit J.val) 0) I J w

def tickOutput {q N k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool) : SimState q (N+2) k → Option Bool
  | some (some (s,I,J,w)) => V.emit s (readInput x I) (w.val.testBit J.val) 0
  | _ => none

private theorem live_after_capture {q N k : ℕ} {ws out : List (Row 128)}
    {s : Fin q} {I : Fin (N+2)} {J : Fin k} {w : Fin (2^k)}
    (h : LiveBank false ws s I J w)
    (hF : ∀ j,j≠replayCursor.latch → j≠replayCursor.count → bankNumbers out j=bankNumbers ws j) :
    LiveBank false out s I J w :=
  ⟨(hF _ (by decide) (by decide)).trans h.zero,(hF _ (by decide) (by decide)).trans h.one,
    (hF _ (by decide) (by decide)).trans h.control,(hF _ (by decide) (by decide)).trans h.position,
    (hF _ (by decide) (by decide)).trans h.workHead,(hF _ (by decide) (by decide)).trans h.workWord,
    (hF _ (by decide) (by decide)).trans h.inputLimit,(hF _ (by decide) (by decide)).trans h.workLimit⟩

set_option maxHeartbeats 1600000 in
theorem writer_case_first {q N b W k : ℕ} (V : BinaryWriter q 1) (s : Fin q)
    (x : Fin N→Bool) (I : Fin (N+2)) (J : Fin k) (w : Fin (2^k))
    (obs : InputSymbol) (old : Bool) (t : ℕ→Symbol) (ws : List (Row 128)) (target : ℕ) (cur : Cursor)
    (hReady : Ready b W t ws) (hB : LiveBank false ws s I J w) (hSt : bankNumbers ws (simStatus false)=0)
    (hCursor : replayCursor.Reads (bankNumbers ws) target cur) (hFit : k≤W) (hSize : max q 3≤2^W)
    (hCount : (cur.observe target (V.emit s obs old 0)).count<2^W) :
    RunBank (writerCase V s obs old) x 0 b W t
      (fun result => StateBank false result (simApply (V.machine.action s obs old 0) I J w) ∧
        replayCursor.Reads (bankNumbers result) target (cur.observe target (V.emit s obs old 0)) ∧
        TickFrame ws result) := by
  obtain ⟨ta,a,d,hA,hRows,hLen,hLeft,hRight,hCur,hKeep⟩ :=
    cursor_action_first replayCursor (V.emit s obs old 0) x 0 b t ws target cur hCursor
      ⟨by decide,by decide⟩ (by rwa [hReady.2.1]) hB.zero hB.one hReady.2.2.1 hReady.1 hReady.rightWidth
  have hAlive := live_after_capture hB hKeep
  have hState := (hKeep (simStatus false) (by decide) (by decide)).trans hSt
  have hw : a.length=W := hLen.trans hReady.2.1
  obtain ⟨u,out,d',hE,hData,hLen',hL,hR,hPost,hFrame⟩ :=
    sim_execute_first false (V.machine.action s obs old 0) x 0 b ta a s I J w hAlive hState (hw.symm ▸ hFit)
      (by rwa [hw]) hLeft hRows (by rwa [hLen])
  rw [hReady.2.1] at hA
  rw [hw] at hE hR
  refine ⟨u,out,_,hA.then hE,⟨hData,hLen'.trans hw,hL,hR⟩,hPost,?_,?_⟩
  · exact ⟨(hFrame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCur.1,
      (hFrame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCur.2.1,
      (hFrame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCur.2.2⟩
  · intro j hj
    exact (hFrame j hj.high hj.control hj.input hj.work hj.word hj.status).trans (hKeep j hj.latch hj.count)

set_option maxHeartbeats 2100000 in
theorem writer_tick_first {q N b W k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    (s : Fin q) (I : Fin (N+2)) (J : Fin k) (w : Fin (2^k)) (t : ℕ→Symbol) (ws : List (Row 128))
    (target : ℕ) (cur : Cursor) (hReady : Ready b W t ws)
    (hB : LiveBank false ws s I J w) (hS : bankNumbers ws (simStatus false)=0)
    (hCursor : replayCursor.Reads (bankNumbers ws) target cur) (hFit : k≤W) (hSize : max q 3≤2^W)
    (hCount : (cur.observe target (V.emit s (readInput x I) (w.val.testBit J.val) 0)).count<2^W) :
    let p : SimState q (N+2) k := some (some (s,I,J,w))
    RunBank (writerTick V) x 0 b W t
      (fun result => StateBank false result (tickConfig V.machine x p) ∧
        replayCursor.Reads (bankNumbers result) target (cur.observe target (tickOutput V x p)) ∧
        TickFrame ws result) := by
  apply read_control_call_first _ (simPC false) (writerAtControl V) s x 0 t ws hReady hB.zero hB.control
  intro ta a ha hSaveA
  have hBA := hB.saved hSaveA
  apply read_raw_call_first (simInput false) (fun obs => readWorkCall false (writerCase V s obs)) x I ta a ha hBA.zero hBA.position
  intro tb mid hb hSaveB
  have hBM := hBA.saved hSaveB
  apply read_work_call_first false (writerCase V s (readInput x I)) x 0 tb mid J w hb hFit hBM.zero hBM.one hBM.workHead hBM.workWord
  intro tc base hc hSaveC
  have hKeep := hSaveA.trans (hSaveB.trans hSaveC)
  have hStatus := (hKeep _ (by decide)).trans hS
  obtain ⟨u,out,db,hRun,hOut,hNext,hCur,hF⟩ :=
    writer_case_first V s x I J w (readInput x I) (w.val.testBit J.val) tc base target cur hc
      (hB.saved hKeep) hStatus (replay_cursor_saved hKeep hCursor) hFit hSize hCount
  exact ⟨u,out,db,hRun,hOut,hNext,hCur,(TickFrame.ofSaved hKeep).trans hF⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
