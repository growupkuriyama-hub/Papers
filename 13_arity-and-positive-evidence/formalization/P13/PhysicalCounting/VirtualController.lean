import P13.PhysicalCounting.VirtualDownPacket
import P13.PhysicalCounting.VirtualDriverCapacity
import P13.PhysicalCounting.BoundedCommandBlocks
import P13.PhysicalChoiceLift

/-! The fixed physical scheduler for virtual-input composition.
A choice handoff selects a downstream instruction, the packet
handoff emits at most one bit, and a status handoff restarts or
halts. There is no virtual tape between the two machines. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput TwoTrack.CommandLoop

abbrev Phase (c : ℕ) := Fin (2+c)
abbrev choosePhase {c : ℕ} : Phase c := leftPC (0 : Fin 2)
abbrev statusPhase {c : ℕ} : Phase c := leftPC (1 : Fin 2)
abbrev packetPhase {c : ℕ} (a : Fin c) : Phase c := rightPC a

def outputReturn {a : ℕ} (r : Fin (a+ControlReadSize 3 128)) : Option (Fin 4) :=
  match finSumFinEquiv.symm r with
  | .inl _ => none
  | .inr p => controlReadTag p

def regularRead (col : Fin 128) := controlRead (by decide : 0<3) initZero col 24

def tagBlock (c : ℕ) (A : AlignedRoutine) (col : Fin 128) : Block c 4 :=
  ⟨A.control+ControlReadSize 3 128,
    choiceLift c (link A.code (regularRead col) A.stop (fun _ => (regularRead col).initial)),
    outputReturn⟩

private theorem output_return_exit {a : ℕ} :
    (fun p : Fin (a+ControlReadSize 3 128) => (outputReturn p).isSome)=
      secondExit (@controlReadStop 128 3) := by
  funext p
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective p
  cases u with
  | inl => simp [outputReturn,secondExit]
  | inr r =>
    simp only [outputReturn,secondExit,Equiv.symm_apply_apply]
    obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective r
    cases v <;> simp [controlReadTag,controlReadStop,secondExit,nodeExit,controlDone]

def chooseBlock (c : ℕ) : Block c 4 :=
  ⟨1,choiceLift c AlignedRoutine.skip.code,fun _ => some 0⟩

def composedBlock {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) (m : Phase c) : Block c 4 :=
  match finSumFinEquiv.symm m with
  | .inl i => if i=0 then chooseBlock c else tagBlock c AlignedRoutine.skip (simStatus true)
  | .inr a => tagBlock c (downPacket A B a) composedEmitCell

@[simp] theorem composed_block_choose {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) :
    composedBlock A B choosePhase=chooseBlock c := by simp [composedBlock,leftPC]

@[simp] theorem composed_block_status {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) :
    composedBlock A B statusPhase=tagBlock c AlignedRoutine.skip (simStatus true) := by
  simp [composedBlock,leftPC,show (1 : Fin 2)≠0 by decide]

@[simp] theorem composed_block_packet {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) (a : Fin c) :
    composedBlock A B (packetPhase a)=tagBlock c (downPacket A B a) composedEmitCell := by simp [composedBlock,rightPC]

def composedWidth {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) : ℕ :=
  ∑ i : Phase c,(composedBlock A B i).controls

theorem composed_fits {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) (i : Phase c) :
    (composedBlock A B i).controls≤composedWidth A B :=
  Finset.single_le_sum (f:=fun j => (composedBlock A B j).controls) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

def routeChoice {c : ℕ} (m : Phase c) (f : Fin 4) (a : Fin c) : CommandLoop.Jump (2+c) :=
  match finSumFinEquiv.symm m with
  | .inl i =>
    if i=0 then .next (packetPhase a) .stay .stay
    else if f=0 then .next choosePhase .stay .stay
    else if f=1 then .accept else .reject
  | .inr _ => .next statusPhase .stay .stay

def composedDriver {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) :
    Driver (2+c) (composedWidth A B) 4 c :=
  blocks (composedBlock A B) (composed_fits A B) choosePhase (fun m f _ _ a => routeChoice m f a)

def controllerEmit {c : ℕ} (m : Phase c) (f : Fin 4) : Option Bool :=
  match finSumFinEquiv.symm m with
  | .inl _ => none
  | .inr _ => if f=1 then some false else if f=2 then some true else none

def composedSource {p q c : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c) :=
  writerDriver (composedDriver A B) controllerEmit

def readyAt {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (m : Phase c) (b : ℕ) (t : ℕ→Symbol) : Config (composedWidth A B) N :=
  alignedAt ((composedDriver A B).cmd m).initial 0 (b+1) t

def LocalReport {c N : ℕ} (F : Block c 4) (x : Fin N→Bool) (b W : ℕ)
    (t u : ℕ→Symbol) (f : Fin 4) : Prop :=
  ∃ pc as, FirstExit F.source x F.exit (alignedAt F.source.initial 0 (b+1) t) as
      (alignedAt pc 0 (b+1) u) ∧ BoundedTrace F.source x (b+1+128*W)
      (alignedAt F.source.initial 0 (b+1) t) as ∧ F.returned pc=some f

/-! The tag decoder preserves the caller predicate on the saved bank. -/
theorem report_tag_keep {c N b W : ℕ} (a : Fin c) (A : AlignedRoutine) (slot : Fin 128)
    (x : Fin N→Bool) (t : ℕ→Symbol) (expected : Fin 3) (P : List (Row 128)→Prop)
    (h : RunBank A x 0 b W t (fun ws => bankNumbers ws initZero=0 ∧ bankNumbers ws slot=expected.val ∧ P ws)) :
    ∃ u ws, LocalReport (tagBlock c A slot) x b W t u expected.castSucc ∧ Ready b W u ws ∧
      ∃ old, P old ∧ Saved old ws := by
  obtain ⟨ta,lo,_,hA,hReady,hZ,hVal,hP⟩ := h
  obtain ⟨pc,as,_,hAS,hAE⟩ := hA.trace
  let R := regularRead slot
  obtain ⟨u,out,bs,_,hBE,hBS,hRows,hLen,hL,hR,hKeep⟩ :=
    control_read_first (by decide : 0<3) initZero slot 24 (by decide) x 0 b ta lo expected hZ hVal
      hReady.2.2.1 hReady.1 hReady.rightWidth
  rw [hReady.2.1] at hBS hR
  have hResume : resumeConfig (fun (_ : Fin A.control) => R.initial)
      (alignedAt pc (0 : Fin (N+2)) (b+1) ta)=alignedAt R.initial 0 (b+1) ta := rfl
  have hEnd := linked_first_exit A.code R A.stop controlReadStop (fun _ => R.initial) x (0 : Fin 1)
    hAE (hResume.symm ▸ hBE)
  obtain ⟨hSpace,_⟩ := hAE.chain_bounded A.code R A.stop (fun _ => R.initial) x (0 : Fin 1)
    hAS (hResume.symm ▸ hBS)
  let r : Fin (A.control+ControlReadSize 3 128) :=
    rightPC (controlReadPC (by decide : 0<3) (C:=128) initZero 24 expected)
  have hTag : outputReturn r=some expected.castSucc := by simp [r,outputReturn,rightPC]
  let hFinal : Ready b W u out := ⟨hRows,hLen.trans hReady.2.1,hL,hR⟩
  have hSave : Saved lo out := fun j hj => congrArg TwoTrack.Counter.value (hKeep j (by intro he; rw [he] at hj; omega))
  refine ⟨u,out,⟨r,(as++0::bs).map (fun _ => a),?_,?_,hTag⟩,hFinal,lo,hP,hSave⟩
  · change FirstExit (choiceLift c (link A.code R A.stop (fun _ => R.initial))) x _ _ _ _
    rw [show (tagBlock c A slot).exit=secondExit (@controlReadStop 128 3) from output_return_exit]
    exact choiceLift_first _ x a _ hEnd
  · exact choiceLift_trace _ x a hSpace

def Reports {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (m : Phase c) (x : Fin N→Bool) (b W : ℕ) (t u : ℕ→Symbol) (f : Fin 4) : Prop :=
  let D := composedDriver A B
  ∃ pc as, FirstExit (D.cmd m) x (D.exit m) (readyAt A B m b t) as (alignedAt pc 0 (b+1) u) ∧
    BoundedTrace (D.cmd m) x (b+1+128*W) (readyAt A B m b t) as ∧ D.returned m pc=some f

theorem lift_local_report {p q c N b W : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (m : Phase c) (x : Fin N→Bool) (t u : ℕ→Symbol) (f : Fin 4)
    (h : LocalReport (composedBlock A B m) x b W t u f) : Reports A B m x b W t u f := by
  obtain ⟨pc,as,hE,hS,hR⟩ := h
  obtain ⟨hA,hB⟩ := (padded_block_returns (composedBlock A B) (composed_fits A B) choosePhase
    (p:=m) (fun m f _ _ a => routeChoice m f a) x _ _ as).mpr ⟨hE,hS⟩
  exact ⟨pc.castLE (composed_fits A B m),as,hA,hB,by simpa [composedDriver,blocks] using hR⟩

theorem driver_cmd_blind {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (m : Phase c) (x : Fin N→Bool) (s : Config (composedWidth A B) N) (a d : Fin c) :
    TwoTrack.step ((composedDriver A B).cmd m) x s a=TwoTrack.step ((composedDriver A B).cmd m) x s d := by
  rcases s with _|(_|⟨pc,i,j,t⟩)
  · rfl
  · rfl
  have hD : ∀ op i w z₁ z₂, (composedBlock A B m).source.action op i w z₁=
      (composedBlock A B m).source.action op i w z₂ := by
    obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective m
    rcases v with f|r
    · fin_cases f <;> intro op i w z₁ z₂ <;> rfl
    · have e : composedBlock A B (finSumFinEquiv (.inr r)) =
          tagBlock c (downPacket A B r) composedEmitCell := composed_block_packet A B r
      rw [e]
      intro op i w z₁ z₂
      rfl
  by_cases hpc : pc.val<(composedBlock A B m).controls
  · simp only [TwoTrack.step,composedDriver,blocks,pad,dif_pos hpc]
    rw [hD _ _ _ a d]
  · simp only [TwoTrack.step,composedDriver,blocks,pad,dif_neg hpc]

def reportedResult {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (m : Phase c) (f : Fin 4) (a : Fin c) (b : ℕ) (t : ℕ→Symbol) : Result (2+c) (composedWidth A B) N :=
  match routeChoice m f a with
  | .next v _ _ => .regular v (readyAt A B v b t)
  | .accept => .accept
  | .reject => .reject

theorem report_resume {p q c N : ℕ} (A : BinaryWriter p 1) (B : BinaryWriter q c)
    (m : Phase c) (pc : Fin (composedWidth A B)) (x : Fin N→Bool)
    (f : Fin 4) (a : Fin c) (b : ℕ) (t : ℕ→Symbol)
    (h : (composedDriver A B).returned m pc=some f) :
    resume (composedDriver A B) x m (alignedAt pc 0 (b+1) t) a=reportedResult A B m f a b t := by
  change padReturned (composedBlock A B m).returned pc=some f at h
  simp only [resume,alignedAt,reportedResult,composedDriver,blocks,h]
  unfold routeChoice
  cases finSumFinEquiv.symm m with
  | inl i => fin_cases i <;> fin_cases f <;> rfl
  | inr i => rfl

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
