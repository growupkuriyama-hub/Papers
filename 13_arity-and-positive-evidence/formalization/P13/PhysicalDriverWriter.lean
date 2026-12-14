import P13.PhysicalWriteOnlyOutput
import P13.PhysicalTableRead.TwoTrackDriverFirstExit

/-! An ALU driver may write on a genuine command return. All arithmetic
microsteps are silent. Its live command sequence determines both the
actual output and the unchanged work-bank frame. -/
namespace P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)

def driverWriter {C K c : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool) :
    SourceWriter (K*Wide.size C) c where
  machine := drive D
  emit pc _ _ _ :=
    let pair := (finProdFinEquiv (m:=K) (n:=Wide.size C)).symm pc
    (Wide.doneFlag pair.2).bind (event pair.1)

def logicalDriverOutput {C K c N : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool)
    (x : Fin N→Bool) (s : Snapshot C K N) : List (Fin c)→List Bool
  | [] => []
  | a::as =>
    (event s.pc ((D.cmd s.pc).effect s.rows).1).toList ++
      match nextLive D x s a with
      | none => []
      | some t => logicalDriverOutput D event x t as

private theorem premature_command_silent {C K c N : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool)
    (x : Fin N→Bool) (p : Fin K) (s : Config (Wide.size C) N) (a : Fin c)
    (h : atExit (Wide.exit (C:=C)) s=false) :
    (driverWriter D event).outputAt x (mapConfig (drivePC p) s) a=none := by
  rcases s with _|(_|⟨pc,i,j,t⟩)
  · rfl
  · rfl
  change (Wide.doneFlag pc).isSome=false at h
  have he : Wide.doneFlag pc=none := by
    cases f : Wide.doneFlag pc <;> simp_all
  simp only [driverWriter,SourceWriter.outputAt,mapConfig,drivePC,Equiv.symm_apply_apply,he,Option.bind_none]
  rfl

theorem macro_silent_until_return {C K c N : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool)
    (x : Fin N→Bool) (p : Fin K) {s t : Config (Wide.size C) N} {as : List (Fin c)}
    (h : FirstExit (D.cmd p).macro x (Wide.exit (C:=C)) s as t) :
    emission (TwoTrack.step (drive D) x) ((driverWriter D event).outputAt x) (mapConfig (drivePC p) s) as=[] := by
  induction h with
  | done => rfl
  | @more s a as t hNo _ ih =>
    rw [emission,premature_command_silent D event x p s a hNo,inside_step D x p s a hNo,ih]
    rfl

theorem driver_return_emits {C K c N : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool)
    (x : Fin N→Bool) (p : Fin K) (f : Bool) (i : Fin (N+2)) (b : ℕ) (u : ℕ→Symbol) (a : Fin c) :
    (driverWriter D event).outputAt x (mapConfig (drivePC p) (Wide.active (Wide.done f) i b u)) a=event p f := by
  simp only [driverWriter,SourceWriter.outputAt,mapConfig,drivePC,Wide.active,Equiv.symm_apply_apply,flag_done,Option.bind_some]
  rfl

private theorem internal_node_before {C K c N : ℕ} (D : Driver C K c) (x : Fin N→Bool)
    (stop : Fin K→Bool) (p : Fin K) (hp : stop p=false)
    {s t : Config (Wide.size C) N} {as : List (Fin c)}
    (h : FirstExit (D.cmd p).macro x (Wide.exit (C:=C)) s as t) :
    BeforeExit (drive D) x (nodeExit stop) (mapConfig (drivePC p) s) as (mapConfig (drivePC p) t) := by
  induction h with
  | done => exact .nil _
  | @more s a as t hNo _ ih =>
    have hStop : atExit (nodeExit stop) (mapConfig (drivePC p) s)=false := by
      rcases s with _|(_|⟨pc,i,j,t⟩)
      · rfl
      · rfl
      · simp [atExit,mapConfig,hp]
    apply BeforeExit.cons hStop
    rwa [inside_step D x p s a hNo]

private theorem writer_before_append {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {exit : Fin q→Bool} {p s t : Config q n} {as bs : List (Fin c)}
    (ha : BeforeExit M x exit p as s) (hb : FirstExit M x exit s bs t) :
    FirstExit M x exit p (as++bs) t := by
  induction ha with
  | nil => exact hb
  | cons hp _ ih => exact .more hp (ih hb)

/-- A single live command produces its return event on the physical
tape. It is safe to concatenate these traces even through back edges. -/
theorem driver_live_emit_before {C K c N : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool)
    (x : Fin N→Bool) (s t : Snapshot C K N) (a : Fin c)
    (hs : nextLive D x s a=some t) (stop : Fin K→Bool) (hp : stop s.pc=false)
    (b : ℕ) (tape : ℕ→Symbol)
    (hl : tape b=marker) (hw : Rows tape (b+1) s.rows) (hr : tape (b+1+C*s.rows.length)=marker) :
    let W := driverWriter D event
    let p := driveStart D s.pc s.inputHead (b+1) tape
    let cap := b+1+C*s.rows.length
    ∃ as u, as.length≤4*(C*s.rows.length)+3 ∧ BoundedTrace W.machine x cap p as ∧
      BeforeExit W.machine x (nodeExit stop) p as (driveStart D t.pc t.inputHead (b+1) u) ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as=(event s.pc ((D.cmd s.pc).effect s.rows).1).toList ∧
      Rows u (b+1) t.rows ∧ t.rows.length=s.rows.length ∧
      ∀ j,j≤b ∨ b+C*s.rows.length<j → u j=tape j := by
  let W := driverWriter D event
  let cmd := D.cmd s.pc
  let f := (cmd.effect s.rows).1
  let cap := b+1+C*s.rows.length
  obtain ⟨d,hNext,hHead,hRows⟩ := next_spec hs
  have hLen : t.rows.length=s.rows.length := by rw [hRows]; exact eval_length ..
  obtain ⟨as,u,hTime,hExit,hS,hData,hFrame⟩ :=
    bank_first_exit cmd.mode cmd.src cmd.dst cmd.flag a x s.inputHead b tape s.rows hl hw hr
  obtain ⟨hRead,hB⟩ := drive_internal D x s.pc hExit hS
  have hE := macro_silent_until_return D event x s.pc hExit
  have hT : driveResume D x s.pc f s.inputHead b u a=driveStart D t.pc t.inputHead (b+1) u := by
    rw [driveResume,hNext]
    simp only [hHead]
  have hStep := (drive_switch D x s.pc f s.inputHead b u a).trans hT
  let p := driveStart D s.pc s.inputHead (b+1) tape
  change read (TwoTrack.step (drive D) x) p as=
    mapConfig (drivePC s.pc) (Wide.active (Wide.done f) s.inputHead b u) at hRead
  change emission (TwoTrack.step (drive D) x) ((driverWriter D event).outputAt x) p as=[] at hE
  have ae : emission (TwoTrack.step W.machine x) (W.outputAt x) p (as++[a])=(event s.pc f).toList := by
    change emission (TwoTrack.step (drive D) x) ((driverWriter D event).outputAt x) p (as++[a])=_
    rw [emission_append,hRead,hE]
    simp only [List.nil_append,emission,driver_return_emits,List.append_nil]
  refine ⟨as++[a],u,?_,hB.append ?_,?_,ae,?_,hLen,hFrame⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  · change BoundedTrace (drive D) x cap (read (TwoTrack.step (drive D) x) p as) _
    rw [hRead]
    refine .cons (show b≤cap by dsimp [cap]; omega) ?_
    change BoundedTrace (drive D) x cap (TwoTrack.step (drive D) x
      (mapConfig (drivePC s.pc) (Wide.active (Wide.done f) s.inputHead b u)) a) []
    rw [hStep]
    exact .nil (by change b+1≤cap; dsimp [cap]; omega)
  · have hBefore := internal_node_before D x stop s.pc hp hExit
    have hAdd {q c n : ℕ} {M : Source q c} {x : Fin n→Bool} {exit : Fin q→Bool}
        {p s t : Config q n} {as bs : List (Fin c)}
        (ha : BeforeExit M x exit p as s) (hb : BeforeExit M x exit s bs t) :
        BeforeExit M x exit p (as++bs) t := by
      induction ha with
      | nil => exact hb
      | cons hp _ ih => exact .cons hp (ih hb)
    apply hAdd hBefore
    have hStop : atExit (nodeExit stop)
        (mapConfig (drivePC s.pc) (Wide.active (C:=C) (Wide.done f) s.inputHead b u))=false := by
      simp [atExit,mapConfig,Wide.active,hp]
    apply BeforeExit.cons hStop
    rw [hStep]
    exact .nil _
  · rwa [hRows]

theorem driver_live_emit {C K c N : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool)
    (x : Fin N→Bool) (s t : Snapshot C K N) (a : Fin c)
    (hs : nextLive D x s a=some t) (b : ℕ) (tape : ℕ→Symbol)
    (hl : tape b=marker) (hw : Rows tape (b+1) s.rows) (hr : tape (b+1+C*s.rows.length)=marker) :
    let W := driverWriter D event
    let p := driveStart D s.pc s.inputHead (b+1) tape
    let cap := b+1+C*s.rows.length
    ∃ as u, as.length≤4*(C*s.rows.length)+3 ∧ BoundedTrace W.machine x cap p as ∧
      read (TwoTrack.step W.machine x) p as=driveStart D t.pc t.inputHead (b+1) u ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as=(event s.pc ((D.cmd s.pc).effect s.rows).1).toList ∧
      Rows u (b+1) t.rows ∧ t.rows.length=s.rows.length ∧
      ∀ j,j≤b ∨ b+C*s.rows.length<j → u j=tape j := by
  obtain ⟨as,u,hT,hB,hR,hO,hRows,hLen,hFrame⟩ := driver_live_emit_before D event x s t a hs
    (fun _ => false) rfl b tape hl hw hr
  exact ⟨as,u,hT,hB,hR.replay,hO,hRows,hLen,hFrame⟩

theorem replay_live_writer {C K c N : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool)
    {x : Fin N→Bool} {s t : Snapshot C K N} {choices : List (Fin c)} (h : LiveRun D x s choices t)
    (b : ℕ) (tape : ℕ→Symbol) (hl : tape b=marker) (hw : Rows tape (b+1) s.rows)
    (hr : tape (b+1+C*s.rows.length)=marker) :
    let W := driverWriter D event
    let p := driveStart D s.pc s.inputHead (b+1) tape
    let cap := b+1+C*s.rows.length
    ∃ as u, as.length≤choices.length*(4*(C*s.rows.length)+3) ∧ BoundedTrace W.machine x cap p as ∧
      read (TwoTrack.step W.machine x) p as=driveStart D t.pc t.inputHead (b+1) u ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as=logicalDriverOutput D event x s choices ∧
      Rows u (b+1) t.rows ∧ (∀ j,j≤b ∨ b+C*s.rows.length<j → u j=tape j) := by
  induction h generalizing tape with
  | nil =>
    exact ⟨[],tape,by simp,.nil (by change b+1≤b+1+C*_; omega),rfl,rfl,hw,fun _ _ => rfl⟩
  | @cons s t z a w he hRun ih =>
    obtain ⟨as,v,hT,hB,hR,hO,hRows,hLen,hFrame⟩ := driver_live_emit D event x s t a he b tape hl hw hr
    have hLeft := (hFrame b (.inl le_rfl)).trans hl
    have hRight : v (b+1+C*t.rows.length)=marker := by
      have hPos : b+C*s.rows.length<b+1+C*s.rows.length := by omega
      rw [hLen,hFrame (b+1+C*s.rows.length) (.inr hPos),hr]
    obtain ⟨bs,u,hT',hB',hR',hO',hRows',hFrame'⟩ := ih v hLeft hRows hRight
    rw [hLen] at hT' hB' hFrame'
    refine ⟨as++bs,u,?_,hB.append (hR.symm ▸ hB'),?_,?_,hRows',
      fun j hj => (hFrame' j hj).trans (hFrame j hj)⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add hT hT').trans_eq (Nat.add_comm _ _)
    · rw [read_append,hR]; exact hR'
    · rw [emission_append,hR,hO,hO']
      simp [logicalDriverOutput,he]

theorem replay_until_writer {C K c N : ℕ} (D : Driver C K c) (event : Fin K→Bool→Option Bool)
    {x : Fin N→Bool} {s t : Snapshot C K N} {choices : List (Fin c)} {stop : Fin K→Bool}
    (h : Until D x stop s choices t)
    (b : ℕ) (tape : ℕ→Symbol) (hl : tape b=marker) (hw : Rows tape (b+1) s.rows)
    (hr : tape (b+1+C*s.rows.length)=marker) :
    let W := driverWriter D event
    let p := driveStart D s.pc s.inputHead (b+1) tape
    let cap := b+1+C*s.rows.length
    ∃ as u, as.length≤choices.length*(4*(C*s.rows.length)+3) ∧ BoundedTrace W.machine x cap p as ∧
      FirstExit W.machine x (nodeExit stop) p as (driveStart D t.pc t.inputHead (b+1) u) ∧
      emission (TwoTrack.step W.machine x) (W.outputAt x) p as=logicalDriverOutput D event x s choices ∧
      Rows u (b+1) t.rows ∧ (∀ j,j≤b ∨ b+C*s.rows.length<j → u j=tape j) := by
  induction h generalizing tape with
  | @done s he =>
    refine ⟨[],tape,by simp,.nil (by change b+1≤b+1+C*_; omega),.done ?_,rfl,hw,fun _ _ => rfl⟩
    simp [driverWriter,driveStart,mapConfig,Wide.active,atExit,he]
  | @more s t z a w hp he hRun ih =>
    obtain ⟨as,v,hT,hB,hR,hO,hRows,hLen,hFrame⟩ :=
      driver_live_emit_before D event x s t a he stop hp b tape hl hw hr
    have hLeft := (hFrame b (.inl le_rfl)).trans hl
    have hRight : v (b+1+C*t.rows.length)=marker := by
      have hPos : b+C*s.rows.length<b+1+C*s.rows.length := by omega
      rw [hLen,hFrame (b+1+C*s.rows.length) (.inr hPos),hr]
    obtain ⟨bs,u,hT',hB',hR',hO',hRows',hFrame'⟩ := ih v hLeft hRows hRight
    rw [hLen] at hT' hB' hFrame'
    refine ⟨as++bs,u,?_,hB.append (hR.replay.symm ▸ hB'),?_,?_,hRows',
      fun j hj => (hFrame' j hj).trans (hFrame j hj)⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add hT hT').trans_eq (Nat.add_comm _ _)
    · exact writer_before_append hR hR'
    · rw [emission_append,hR.replay,hO,hO']
      simp [logicalDriverOutput,he]

end P11.Complexity.WorkTape.TwoTrack.WriteOnlyOutput
