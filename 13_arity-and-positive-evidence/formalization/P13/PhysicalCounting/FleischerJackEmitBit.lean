import P13.PhysicalBitWriter
import P13.PhysicalFooterWriter
import P13.PhysicalPreparedQuery
import P13.PhysicalCounting.FleischerJackPayloadIndex
import P13.PhysicalCounting.FleischerJackPackCell

/-! Prepare and emit one computed reduction bit. The cell value
itself and output address are protected; only the writer's own
scratch columns are reinitialized. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value marker)
open DiagnosticColumns

def AlignedRoutine.silentWriter (A : AlignedRoutine) : SourceWriter A.control 1 :=
  ⟨A.code,fun _ _ _ _ => none⟩

theorem silent_emission {q c n : ℕ} (A : SourceWriter q c)
    (x : Fin n→Bool) (p : Config q n) (as : List (Fin c))
    (h : ∀ k i b a,A.emit k i b a=none) :
    emission (TwoTrack.step A.machine x) (A.outputAt x) p as=[] := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih =>
    rw [emission,ih]
    rcases p with _|(_|⟨s,i,j,t⟩) <;> simp [SourceWriter.outputAt,h]

theorem AlignedRun.silent_call {N d b cap : ℕ} {x : Fin N→Bool} {i : Fin (N+2)}
    {A : AlignedRoutine} {t u : ℕ→Symbol} (h : AlignedRun A x i b cap d t u) :
    ∃ pc, WriterCall A.silentWriter x A.stop cap d
      (alignedAt A.code.initial i b t) (alignedAt pc i b u) [] := by
  obtain ⟨pc,as,hT,hB,hE⟩ := h.trace
  exact ⟨pc,⟨⟨as,hT,hE,hB,silent_emission A.silentWriter x _ as (fun _ _ _ _ => rfl)⟩⟩⟩

def fjEmitSelect : Fin 8↪Fin 128 := ⟨![123,124,125,126,127,120,121,fjCellColumn],by decide⟩

def fjEmitCopies : List (Fin 128×Fin 128) :=
  [(initZero,123),(fjBitRemainderCol,124),(fjDivOneCol,125),(fjCellColumn,126),
   (initZero,120),(fjDivOneCol,121)]

def fjEmitPrep := copyRoutine initZero fjEmitCopies
def fjEmitter := writeWideBit fjEmitSelect
def fjEmitReady := linkWriter fjEmitPrep.silentWriter fjEmitter fjEmitPrep.stop
  (fun _ => fjEmitter.machine.initial)

def fjEmitReadyExit : Fin (virtualControls fjEmitReady.machine)→Bool := secondExit (writeWideBitExit fjEmitSelect)

def FjBitStable (k : Fin 128) : Prop := (∀ j,k≠fjEmitSelect j) ∨ k=fjCellColumn

instance (k : Fin 128) : Decidable (FjBitStable k) := by unfold FjBitStable; infer_instance

theorem fj_emit_bit_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (j : ℕ)
    (h0 : bankNumbers ws initZero=0) (hOne : bankNumbers ws fjDivOneCol=1)
    (hIdx : bankNumbers ws fjBitRemainderCol=j) (hFit : j<ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out debit pc, WriterCall fjEmitReady x fjEmitReadyExit (b+1+128*ws.length) debit
      (alignedAt fjEmitReady.machine.initial i (b+1) t) (alignedAt pc i (b+1) u)
      [(bankNumbers ws fjCellColumn).testBit j] ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      (∀ k,FjBitStable k → bankNumbers out k=bankNumbers ws k) := by
  obtain ⟨tA,hA,hDataA,hLA,hRA⟩ := copy_routine_first initZero fjEmitCopies x i b t ws hL hRows hR
  let ys := runCopies fjEmitCopies ws
  have hLenA : ys.length=ws.length := runCopies_length _ _
  have cp (r s : Fin 128) (h : copyOrigin fjEmitCopies r=s) :
      column r ys=column s ws :=
    (runCopies_column fjEmitCopies ws r).trans (congrArg (fun k => column k ws) h)
  have hZ := (congrArg value (cp (fjEmitSelect 0) initZero (by decide))).trans h0
  have hI := (congrArg value (cp (fjEmitSelect 1) fjBitRemainderCol (by decide))).trans hIdx
  have hM := (congrArg value (cp (fjEmitSelect 2) fjDivOneCol (by decide))).trans hOne
  have hQ := (congrArg value (cp (fjEmitSelect 5) initZero (by decide))).trans h0
  have hO := (congrArg value (cp (fjEmitSelect 6) fjDivOneCol (by decide))).trans hOne
  have hCopy := (cp (fjEmitSelect 3) fjCellColumn (by decide)).trans
    (cp (fjEmitSelect 7) fjCellColumn (by decide)).symm
  obtain ⟨as,u,out,hTime,hE,hB,hOut,hData,hLen,hKeepCell,hKeep,hLeft,hRight⟩ :=
    physical_write_work_bit_first fjEmitSelect x i b tA ys j hZ hI hM hQ hO hCopy
      (by rwa [hLenA]) hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hRight
  change emission (TwoTrack.step fjEmitter.machine x) (fjEmitter.outputAt x)
    (alignedAt fjEmitter.machine.initial i (b+1) tA) as=[(value (column (fjEmitSelect 7) ys)).testBit j] at hOut
  rw [cp _ _ (by decide : copyOrigin fjEmitCopies (fjEmitSelect 7)=fjCellColumn)] at hOut
  obtain ⟨s,hCall⟩ := hA.silent_call
  let pc : Fin (virtualControls fjEmitter.machine) := rightPC (2 : Fin 3)
  have hTail : WriterCall fjEmitter x (writeWideBitExit fjEmitSelect) (b+1+128*ws.length) as.length
      (alignedAt fjEmitter.machine.initial i (b+1) tA) (alignedAt pc i (b+1) u)
      [(bankNumbers ws fjCellColumn).testBit j] := ⟨⟨as,le_rfl,hE,hB,hOut⟩⟩
  have hJoin := WriterCall.link (resume:=fun _ => fjEmitter.machine.initial) 0 hCall hTail
  refine ⟨u,out,_,rightPC pc,hJoin,hData,hLen.trans hLenA,hLeft,hRight,?_⟩
  intro k hk
  rcases hk with h|rfl
  · have hn : k∉Set.range fjEmitSelect := by rintro ⟨m,e⟩; exact h m e.symm
    have h1 : k≠(123:Fin 128) := h 0
    have h2 : k≠(124:Fin 128) := h 1
    have h3 : k≠(125:Fin 128) := h 2
    have h4 : k≠(126:Fin 128) := h 3
    have h5 : k≠(120:Fin 128) := h 5
    have h6 : k≠(121:Fin 128) := h 6
    have he : copyOrigin fjEmitCopies k=k := by simp [copyOrigin,fjEmitCopies,h1,h2,h3,h4,h5,h6]
    exact congrArg value ((hKeep k hn).trans (cp _ _ he))
  · exact congrArg value (hKeepCell.trans (cp (fjEmitSelect 7) fjCellColumn (by decide)))

end P13.Diagnostics.Indexed.PhysicalAdapter
