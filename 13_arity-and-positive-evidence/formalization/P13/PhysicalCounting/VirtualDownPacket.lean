import P13.PhysicalCounting.VirtualInputFeeder
import P13.PhysicalSourceRead

/-! One downstream packet, after choosing its original nondeterministic
choice symbol. The upstream replay computes the input observation on
demand. A three-valued emission code is saved before taking the
original instruction, including for a halting transition. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (symbolPC)

abbrev composedEmitCell : Fin 128 := 52

def emissionTag : Option Bool→Fin 3
  | none => 0
  | some false => 1
  | some true => 2

def tagEmission (s : Fin 3) : Option Bool :=
  if s=0 then none else some (s=2)

@[simp] theorem tag_emission_exact (a : Option Bool) : tagEmission (emissionTag a)=a := by
  cases a with
  | none => rfl
  | some f => cases f <;> decide

def downCase {q c : ℕ} (B : BinaryWriter q c) (choice : Fin c) (s : Fin q)
    (obs : InputSymbol) (bit : Bool) : AlignedRoutine :=
  (loadConstant composedEmitCell (emissionTag (B.emit s obs bit choice)).val).thenCall
    (simExecute true (B.machine.action s obs bit choice))

def downAtControl {q c : ℕ} (B : BinaryWriter q c) (choice : Fin c) (s : Fin q) : AlignedRoutine :=
  readControlCall (by decide : 0<4) observedVirtualSymbol
    (fun tag => readWorkCall true (downCase B choice s (tagSymbol tag)))

def downAtInput {q c : ℕ} (B : BinaryWriter q c) (choice : Fin c) : AlignedRoutine :=
  readControlCall (Nat.zero_lt_of_lt B.machine.initial.isLt) (simPC true) (downAtControl B choice)

def downPacket {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) (choice : Fin c) : AlignedRoutine :=
  (feedVirtual A).thenCall (downAtInput B choice)

def downEmission {q c n k : ℕ} (B : BinaryWriter q c) (y : Fin n→Bool)
    (p : Packed q n k) (a : Fin c) : Option Bool :=
  match p with
  | some (some (s,I,J,w)) => B.emit s (readInput y I) (w.val.testBit J.val) a
  | _ => none

private theorem packed_step_is_case {q c n k : ℕ} (M : Program q c) (y : Fin n→Bool)
    (a : Fin c) (s : Fin q) (I : Fin (n+2)) (J : Fin (k+1)) (w : Fin (2^(k+1))) :
    packedStep M y (some (some (s,I,J,w))) a=
      simApply (M.action s (readInput y I) (w.val.testBit J.val) a) I J w := by
  simp only [packedStep]
  cases M.action s (readInput y I) (w.val.testBit J.val) a with
  | accept => rfl
  | reject => rfl
  | next p f di dj =>
    cases hI : move di I <;> cases hJ : move dj J <;> simp [simApply,hI,hJ]

theorem FeederFields.saved {N k : ℕ} {a b : List (Row 128)} (h : FeederFields N k a)
    (hK : Saved a b) : FeederFields N k b :=
  ⟨(hK _ (by decide)).trans h.zero,(hK _ (by decide)).trans h.one,
    (hK _ (by decide)).trans h.inputSize,(hK _ (by decide)).trans h.workSize⟩

def DownPost {q n k N u : ℕ} (state : Packed q n k) (e : Option Bool)
    (out : List (Row 128)) : Prop :=
  StateBank true out state ∧ bankNumbers out composedEmitCell=(emissionTag e).val ∧ FeederFields N u out

private instance tickKeptDec (j : Fin 128) : Decidable (TickKept j) :=
  decidable_of_iff (44≤j.val ∧ j≠simPC false ∧ j≠simInput false ∧ j≠simHead false ∧
    j≠simWord false ∧ j≠simStatus false ∧ j≠replayCursor.count ∧ j≠replayCursor.latch)
    ⟨fun ⟨h,a,b,c,d,e,f,g⟩ => ⟨h,a,b,c,d,e,f,g⟩,fun ⟨h,a,b,c,d,e,f,g⟩ => ⟨h,a,b,c,d,e,f,g⟩⟩

private instance feederKeepsDec (j : Fin 128) : Decidable (FeederKeeps j) := by
  unfold FeederKeeps ResetKept
  infer_instance

set_option maxHeartbeats 1900000 in
theorem down_packet_first {p q c N b W slope shift k : ℕ}
    (A : BinaryWriter p 1) (B : BinaryWriter q c) (choice : Fin c) (x : Fin N→Bool) (out : List Bool)
    (s : Fin q) (I : Fin (out.length+2)) (J : Fin (k+1)) (w : Fin (2^(k+1)))
    (t : ℕ→Symbol) (ws : List (Row 128)) (hReady : Ready b W t ws)
    (hMeta : FeederFields N (slope*inputBits N+shift) ws)
    (hB : LiveBank true ws s I J w) (hSt : bankNumbers ws (simStatus true)=0)
    (hFit : slope*inputBits N+shift+1≤W) (hFitDown : k+1≤W)
    (hCapacity : replayWidth p slope shift N≤W) (hSize : max p 4≤2^W) (hSizeDown : max q 3≤2^W)
    (hSpace : ∀ as, Within A.machine x (slope*inputBits N+shift) (unboundedStart A.machine) as)
    (report : List (Fin 1))
    (hTotal : read (unboundedStep A.machine x) (unboundedStart A.machine) report=none)
    (hOutput : emission (unboundedStep A.machine x) (A.outputAt x) (unboundedStart A.machine) report=out) :
    let y := listInput out
    let cfg : Packed q out.length k := some (some (s,I,J,w))
    RunBank (downPacket A B choice) x 0 b W t
      (fun result => DownPost (N:=N) (u:=slope*inputBits N+shift) (packedStep B.machine y cfg choice)
        (downEmission B y cfg choice) result) := by
  obtain ⟨ta,a,da,hA,hReadyA,hObs,_,hKeep⟩ :=
    feed_virtual_first A x t ws out I hReady hMeta hB.position hFit hCapacity hSize hSpace report hTotal hOutput
  have keep (j : Fin 7) : bankNumbers a (simSlot true j)=bankNumbers ws (simSlot true j) :=
    hKeep _ ((by decide : ∀ j,FeederKeeps (simSlot true j)) j)
  have hZA := (hKeep _ (by decide)).trans hMeta.zero
  have hOA := (hKeep _ (by decide)).trans hMeta.one
  have hBA : LiveBank true a s I J w :=
    ⟨hZA,hOA,(keep 0).trans hB.control,(keep 1).trans hB.position,(keep 2).trans hB.workHead,
      (keep 3).trans hB.workWord,(keep 4).trans hB.inputLimit,(keep 5).trans hB.workLimit⟩
  have hLiveA := (keep 6).trans hSt
  have hMetaA : FeederFields N (slope*inputBits N+shift) a :=
    ⟨hZA,hOA,(hKeep _ (by decide)).trans hMeta.inputSize,(hKeep _ (by decide)).trans hMeta.workSize⟩
  have hLater : RunBank (downAtInput B choice) x 0 b W ta
      (fun result => DownPost (N:=N) (u:=slope*inputBits N+shift)
         (packedStep B.machine (listInput out) (some (some (s,I,J,w))) choice)
         (downEmission B (listInput out) (some (some (s,I,J,w))) choice) result) := by
    let tA := ta
    let hB₀ := hBA
    let hSt₀ := hLiveA
    let hM₀ := hMetaA
    let hObs₀ := hObs
    apply read_control_call_first _ (simPC true) (downAtControl B choice) s x 0 tA a hReadyA hB₀.zero hB₀.control
    intro tb mid hReadyB hKeepB
    apply read_control_call_first (by decide : 0<4) observedVirtualSymbol
      (fun tag => readWorkCall true (downCase B choice s (tagSymbol tag))) (symbolPC (readInput (listInput out) I))
      x 0 tb mid hReadyB ((hKeepB _ (by decide)).trans hB₀.zero) ((hKeepB _ (by decide)).trans hObs₀)
    intro tc work hReadyC hKeepC
    rw [tagSymbol_roundtrip (readInput (listInput out) I)]
    have hBC := hB₀.saved (hKeepB.trans hKeepC)
    apply read_work_call_first true (downCase B choice s (readInput (listInput out) I)) x 0 tc work J w
      hReadyC hFitDown hBC.zero hBC.one hBC.workHead hBC.workWord
    intro te fin hReadyE hKeepE
    have hSaved := hKeepB.trans (hKeepC.trans hKeepE)
    have hBE := hB₀.saved hSaved
    have hMetaE := hM₀.saved hSaved
    let obs := readInput (listInput out) I
    let bit := w.val.testBit J.val
    let e := B.emit s obs bit choice
    let tag := emissionTag e
    have hTagFit : tag.val<2^fin.length := by
      rw [hReadyE.2.1]
      exact tag.isLt.trans_le ((le_max_right _ _).trans hSizeDown)
    obtain ⟨tf,src,dt,hC,hRowsC,hLenC,hL,hR,hNums⟩ :=
      load_constant_first composedEmitCell tag.val x 0 b te fin (by decide) hBE.zero hTagFit
        hReadyE.2.2.1 hReadyE.1 hReadyE.rightWidth
    have hGet (j : Fin 128) (hj : j≠composedEmitCell) : bankNumbers src j=bankNumbers fin j := by
      rw [hNums,Function.update_of_ne hj]
    have hBC' : LiveBank true src s I J w :=
      ⟨(hGet _ (by decide)).trans hBE.zero,(hGet _ (by decide)).trans hBE.one,
        (hGet _ (by decide)).trans hBE.control,(hGet _ (by decide)).trans hBE.position,
        (hGet _ (by decide)).trans hBE.workHead,(hGet _ (by decide)).trans hBE.workWord,
        (hGet _ (by decide)).trans hBE.inputLimit,(hGet _ (by decide)).trans hBE.workLimit⟩
    have hSt' := (hGet _ (by decide)).trans ((hSaved _ (by decide)).trans hSt₀)
    have hLen : src.length=W := hLenC.trans hReadyE.2.1
    obtain ⟨u,res,dp,hD,hData,hLenD,hLD,hRD,hState,hPreserve⟩ :=
      sim_execute_first true (B.machine.action s obs bit choice) x 0 b tf src s I J w hBC' hSt'
        (hLen.symm ▸ hFitDown) (by rwa [hLen]) hL hRowsC (by rwa [hLenC])
    rw [hReadyE.2.1] at hC
    rw [hLen] at hD hRD
    have getEmit : bankNumbers res composedEmitCell=tag.val :=
      (hPreserve _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by rw [hNums,Function.update_self])
    have keepEnd (j : Fin 128) (hj : 44≤j.val) (h0 : j≠composedEmitCell) (h1 : j≠simPC true)
        (h2 : j≠simInput true) (h3 : j≠simHead true) (h4 : j≠simWord true) (h5 : j≠simStatus true) :
        bankNumbers res j=bankNumbers fin j := (hPreserve j hj h1 h2 h3 h4 h5).trans (hGet j h0)
    refine ⟨u,res,_,hC.then hD,⟨hData,hLenD.trans hLen,hLD,hRD⟩,?_,getEmit,?_⟩
    · rwa [packed_step_is_case]
    · exact ⟨(keepEnd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMetaE.zero,
        (keepEnd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMetaE.one,
        (keepEnd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMetaE.inputSize,
        (keepEnd _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMetaE.workSize⟩
  obtain ⟨u,res,_,hRest,hFinal,hPost⟩ := hLater
  exact ⟨u,res,_,hA.then hRest,hFinal,hPost⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
