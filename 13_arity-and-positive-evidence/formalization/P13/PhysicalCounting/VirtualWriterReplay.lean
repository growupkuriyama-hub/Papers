import P13.PhysicalCounting.VirtualWriterTick
import P13.PhysicalLoopExit

/-! Connect the tape-level cursor tick to the total writer's exact
bounded trace. The controller restarts on the live tag only, never by
unrolling the data-dependent number of simulated source steps. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (marker value)

def writerStatus {q : ℕ} (V : BinaryWriter q 1) :
    Source ((writerTick V).control+ControlReadSize 3 128) 1 :=
  link (writerTick V).code (controlRead (by decide : 0<3) initZero (simStatus false) 22)
    (writerTick V).stop (fun _ => (controlRead (by decide : 0<3) initZero (simStatus false) 22).initial)

abbrev WriterStatusSize {q : ℕ} (V : BinaryWriter q 1) := (writerTick V).control+ControlReadSize 3 128

def writerStatusPC {q : ℕ} (V : BinaryWriter q 1) (s : Fin 3) : Fin (WriterStatusSize V) :=
  rightPC (controlReadPC (by decide : 0<3) (C:=128) initZero 22 s)

def writerStatusTag {q : ℕ} (V : BinaryWriter q 1) (pc : Fin (WriterStatusSize V)) : Option (Fin 4) :=
  match finSumFinEquiv.symm pc with
  | .inl _ => none
  | .inr r => controlReadTag r

@[simp] theorem writer_status_tag {q : ℕ} (V : BinaryWriter q 1) (s : Fin 3) :
    writerStatusTag V (writerStatusPC V s)=some s.castSucc := by
  simp [writerStatusTag,writerStatusPC,rightPC]

def writerAgain {q : ℕ} (V : BinaryWriter q 1) (pc : Fin (WriterStatusSize V)) : Bool :=
  writerStatusTag V pc == some 0

def writerStop {q : ℕ} (V : BinaryWriter q 1) (pc : Fin (WriterStatusSize V)) : Bool :=
  (writerStatusTag V pc).isSome && !(writerAgain V pc)

def writerReplay {q : ℕ} (V : BinaryWriter q 1) : AlignedRoutine :=
  ⟨WriterStatusSize V,looping (writerStatus V) (writerAgain V),writerStop V⟩

def statusOf {q N k : ℕ} : SimState q (N+2) k→Fin 3
  | none => 1
  | some none => 2
  | some (some _) => 0

private theorem status_value {q N k : ℕ} {p : SimState q (N+2) k} {ws : List (Row 128)}
    (h : StateBank false ws p) : bankNumbers ws (simStatus false)=(statusOf p).val := by
  rcases p with _|(_|⟨s,I,J,w⟩)
  · exact h
  · exact h
  · exact h.1

private theorem tag_is_exit {q : ℕ} (V : BinaryWriter q 1) (pc : Fin (WriterStatusSize V)) :
    (writerAgain V pc || writerStop V pc)=secondExit (@controlReadStop 128 3) pc := by
  unfold writerStop writerAgain writerStatusTag secondExit
  cases h : finSumFinEquiv.symm pc with
  | inl => rfl
  | inr r =>
    simp only [h]
    unfold controlReadTag controlReadStop secondExit
    rcases r with ⟨r,hr⟩
    generalize he : (finSumFinEquiv (m:=2*Wide.size 128) (n:=(3+(3+1))*Wide.size 128)).symm ⟨r,hr⟩=p
    cases p with
    | inl => rfl
    | inr v =>
      simp only [nodeExit]
      generalize (finProdFinEquiv (m:=3+(3+1)) (n:=Wide.size 128)).symm v = z
      exact (by decide : ∀ a : Fin 7, ((decodedControl 3 a == some 0) ||
        ((decodedControl 3 a).isSome && !(decodedControl 3 a == some 0))) = controlDone 3 a) z.1

def ReplayPost {q N k : ℕ} (ws : List (Row 128)) (target : ℕ) (cur : Cursor)
    (p : SimState q (N+2) k) (out : List (Row 128)) : Prop :=
  StateBank false out p ∧ replayCursor.Reads (bankNumbers out) target cur ∧ TickFrame ws out

set_option maxHeartbeats 1700000 in
theorem writer_cycle_first {q N b W k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    (s : Fin q) (I : Fin (N+2)) (J : Fin k) (w : Fin (2^k)) (t : ℕ→Symbol) (ws : List (Row 128))
    (target : ℕ) (cur : Cursor) (hReady : Ready b W t ws)
    (hB : LiveBank false ws s I J w) (hSt : bankNumbers ws (simStatus false)=0)
    (hCursor : replayCursor.Reads (bankNumbers ws) target cur) (hFit : k≤W)
    (hSize : max q 3≤2^W) (hCount : (cur.observe target (V.emit s (readInput x I) (w.val.testBit J.val) 0)).count<2^W) :
    let start := alignedAt (writerStatus V).initial (0 : Fin (N+2)) (b+1) t
    let p : SimState q (N+2) k := some (some (s,I,J,w))
    let p' := tickConfig V.machine x p
    ∃ u out as,
      FirstExit (writerStatus V) x (fun pc => writerAgain V pc || writerStop V pc) start as
        (alignedAt (writerStatusPC V (statusOf p')) (0 : Fin (N+2)) (b+1) u) ∧
      BoundedTrace (writerStatus V) x (b+1+128*W) start as ∧
      Ready b W u out ∧ ReplayPost ws target (cur.observe target (tickOutput V x p)) p' out := by
  obtain ⟨ta,a,_,hA,hReadyA,hState,hCur,hFrame⟩ :=
    writer_tick_first V x s I J w t ws target cur hReady hB hSt hCursor hFit hSize hCount
  obtain ⟨pc,as,_,hAS,hAE⟩ := hA.trace
  let Q := controlRead (by decide : 0<3) initZero (simStatus false) 22
  have hz := (hFrame _ ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩).trans hB.zero
  obtain ⟨u,out,bs,_,hBE,hBS,hRows,hLen,hL,hR,hKeep⟩ :=
    control_read_first (by decide : 0<3) initZero (simStatus false) 22 (by decide) x 0 b ta a
      (statusOf (tickConfig V.machine x (some (some (s,I,J,w))))) hz (status_value hState)
      hReadyA.2.2.1 hReadyA.1 hReadyA.rightWidth
  rw [hReadyA.2.1] at hBS hR
  have he : resumeConfig (fun (_ : Fin (writerTick V).control) => Q.initial) (alignedAt pc (0 : Fin (N+2)) (b+1) ta)=
      alignedAt Q.initial (0 : Fin (N+2)) (b+1) ta := rfl
  have hExit := linked_first_exit (writerTick V).code Q (writerTick V).stop controlReadStop
    (fun _ => Q.initial) x (0 : Fin 1) hAE (he.symm ▸ hBE)
  obtain ⟨hSpace,_⟩ := hAE.chain_bounded (writerTick V).code Q (writerTick V).stop
    (fun _ => Q.initial) x (0 : Fin 1) hAS (he.symm ▸ hBS)
  have hEq : (fun pc => writerAgain V pc || writerStop V pc)=secondExit (@controlReadStop 128 3) :=
    funext (tag_is_exit V)
  have hSave : Saved a out := fun j hj => congrArg value (hKeep j (by intro hh; rw [hh] at hj; omega))
  have hKeepStatus := hSave (simStatus false) (sim_data_high false 6)
  have hOut : StateBank false out (tickConfig V.machine x (some (some (s,I,J,w)))) := by
    generalize heq : tickConfig V.machine x (some (some (s,I,J,w))) = p at hState ⊢
    rcases p with _|(_|⟨p,pi,pj,pw⟩)
    · exact hKeepStatus.trans hState
    · exact hKeepStatus.trans hState
    · exact ⟨hKeepStatus.trans hState.1,hState.2.saved hSave⟩
  refine ⟨u,out,as++0::bs,?_,hSpace,⟨hRows,hLen.trans hReadyA.2.1,hL,hR⟩,
    hOut,replay_cursor_saved hSave hCur,hFrame.trans (.ofSaved hSave)⟩
  rw [hEq]
  exact hExit

theorem tick_config_packed {q N k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool) (p : Packed q N k) :
    tickConfig V.machine x p=packedStep V.machine x p 0 := by
  rcases p with _|(_|⟨s,I,J,w⟩)
  · rfl
  · rfl
  · simp only [tickConfig,packedStep]
    cases V.machine.action s (readInput x I) (w.val.testBit J.val) 0 with
    | accept => rfl
    | reject => rfl
    | next r f di dj =>
      cases hi : move di I <;> cases hj : move dj J <;> simp [simApply,hi,hj]

def replayModel {q N k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    (target : ℕ) (p : Packed q N k) (cur : Cursor) (as : List (Fin 1)) : Cursor :=
  foldCursor (packedStep V.machine x) (fun p _ => tickOutput V x p) target p cur as

private theorem cursor_count_incr (target : ℕ) (cur : Cursor) (a : Option Bool) :
    (cur.observe target a).count≤cur.count+1 := by cases a <;> simp [Cursor.observe]

private theorem folded_halt {q N k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    (target : ℕ) (cur : Cursor) (as : List (Fin 1)) :
    replayModel (k:=k) V x target none cur as=cur := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

private theorem rejected_run {q N k : ℕ} (M : Program q 1) (x : Fin N→Bool) (as : List (Fin 1)) :
    read (packedStep (k:=k) M x) (some none) as=some none := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

set_option maxHeartbeats 1900000 in
theorem writer_replay_first {q N b W k : ℕ} (V : BinaryWriter q 1) (x : Fin N→Bool)
    (as : List (Fin 1)) (s : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (w : Fin (2^(k+1)))
    (t : ℕ→Symbol) (ws : List (Row 128)) (target : ℕ) (cur : Cursor) (hReady : Ready b W t ws)
    (hB : LiveBank false ws s I J w) (hState : bankNumbers ws (simStatus false)=0)
    (hCursor : replayCursor.Reads (bankNumbers ws) target cur)
    (hFit : k+1≤W) (hSize : max q 3≤2^W) (hCount : cur.count+as.length<2^W)
    (hAcc : read (packedStep V.machine x) (some (some (s,I,J,w))) as=none) :
    ∃ u out steps,
      FirstExit (writerReplay V).code x (writerReplay V).stop (alignedAt (writerReplay V).code.initial (0 : Fin (N+2)) (b+1) t)
        steps (alignedAt (writerStatusPC V 1) (0 : Fin (N+2)) (b+1) u) ∧
      BoundedTrace (writerReplay V).code x (b+1+128*W)
        (alignedAt (writerReplay V).code.initial (0 : Fin (N+2)) (b+1) t) steps ∧
      Ready b W u out ∧
      ReplayPost (q:=q) (N:=N) (k:=k+1) ws target
        (replayModel V x target (some (some (s,I,J,w))) cur as) none out := by
  induction as generalizing s I J w t ws cur with
  | nil => cases hAcc
  | cons a as ih =>
    have ha : a=0 := Subsingleton.elim _ _
    subst a
    let p : Packed q N k := some (some (s,I,J,w))
    let p' := packedStep V.machine x p 0
    let cur' := cur.observe target (tickOutput V x p)
    have hCur : cur'.count≤cur.count+1 := cursor_count_incr _ _ _
    have hFitCur : cur'.count+as.length<2^W := by simp only [List.length_cons] at hCount; omega
    have hFitTick : cur'.count<2^W := by omega
    obtain ⟨u,out,ps,hE,hS,hReady',hP⟩ :=
      writer_cycle_first V x s I J w t ws target cur hReady hB hState hCursor hFit hSize hFitTick
    rw [tick_config_packed] at hE hP
    change read (packedStep V.machine x) p' as=none at hAcc
    change FirstExit _ _ _ _ ps (alignedAt (writerStatusPC V (statusOf p')) (0 : Fin (N+2)) (b+1) u) at hE
    change ReplayPost ws target cur' p' out at hP
    change ∃ v res seq, _ ∧ _ ∧ Ready b W v res ∧
      ReplayPost (q:=q) (N:=N) (k:=k+1) ws target (replayModel V x target p' cur' as) none res
    rcases hp : p' with _|(_|⟨s',I',J',w'⟩)
    · rw [hp] at hE hP
      have hStop : atExit (writerStop V) (alignedAt (writerStatusPC V (statusOf (none : Packed q N k))) (0 : Fin (N+2)) (b+1) u)=true := by
        simp [atExit,alignedAt,statusOf,writerStop,writerAgain]
      obtain ⟨hExit,hBound⟩ := looping_finish _ _ _ x hE hS hStop
      exact ⟨u,out,ps,hExit,hBound,hReady',by rwa [folded_halt]⟩
    · rw [hp,rejected_run] at hAcc
      contradiction
    · rw [hp] at hE hP hAcc
      obtain ⟨v,res,bs,hN,hNS,hF,hP'⟩ :=
        ih s' I' J' w' u out cur' hReady' hP.1.2 hP.1.1 hP.2.1 hFitCur hAcc
      have hAgain : atExit (writerAgain V) (alignedAt (writerStatusPC V (statusOf
          (some (some (s',I',J',w')) : Packed q N k))) (0 : Fin (N+2)) (b+1) u)=true := by
        simp [atExit,alignedAt,statusOf,writerAgain]
      have hStop : atExit (writerStop V) (alignedAt (writerStatusPC V (statusOf
          (some (some (s',I',J',w')) : Packed q N k))) (0 : Fin (N+2)) (b+1) u)=false := by
        simp [atExit,alignedAt,statusOf,writerStop,writerAgain]
      have hRestart : restartAt (writerStatus V)
          (alignedAt (writerStatusPC V (statusOf (some (some (s',I',J',w')) : Packed q N k))) (0 : Fin (N+2)) (b+1) u)=
          alignedAt (writerReplay V).code.initial (0 : Fin (N+2)) (b+1) u := rfl
      obtain ⟨hExit,hBound⟩ := looping_iteration _ _ _ x (0 : Fin 1) hE hS hAgain hStop
        (hRestart.symm ▸ hN) (hRestart.symm ▸ hNS)
      exact ⟨v,res,ps++0::bs,hExit,hBound,hF,hP'.1,hP'.2.1,hP.2.2.trans hP'.2.2⟩

end P13.Diagnostics.Indexed.PhysicalAdapter.VirtualInput
