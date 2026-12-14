import P13.PhysicalTableRead.TwoTrackWideExit

/-! A reusable fixed-control dispatcher for bank commands. Operand
indices are fixed per command. Only the command's exit can jump to
another command; the jump may also move the read-only input head. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker)

structure Command (C : ℕ) where
  mode : Register.Mode
  src : Fin C
  dst : Fin C
  flag : Bool

def Command.macro {C c : ℕ} (op : Command C) : Source (size C) c :=
  program op.mode op.src op.dst op.flag

def Command.effect {C : ℕ} (op : Command C) (ws : List (Row C)) : Bool × List (Row C) :=
  evaluate op.mode op.src op.dst op.flag ws

inductive Jump (K : ℕ) where
  | next (p : Fin K) (inputMove : Direction)
  | accept
  | reject

structure Driver (C K c : ℕ) where
  cmd : Fin K → Command C
  entry : Fin K
  branch : Fin K → Bool → InputSymbol → Fin c → Jump K

def drivePC {C K : ℕ} (p : Fin K) (s : Fin (size C)) : Fin (K*size C) :=
  finProdFinEquiv (p,s)

def driveAction {C K c : ℕ} (D : Driver C K c) (p : Fin K) (s : Fin (size C))
    (x : InputSymbol) (b : Symbol) (a : Fin c) : Op (K*size C) :=
  match doneFlag (C:=C) s with
  | none => mapOp (drivePC p) ((D.cmd p).macro.action s x b a)
  | some f =>
    match D.branch p f x a with
    | .next q d => .next (drivePC q ((D.cmd q).macro (c:=c)).initial) b d .right
    | .accept => .accept
    | .reject => .reject

def drive {C K c : ℕ} (D : Driver C K c) : Source (K*size C) c where
  initial := drivePC D.entry ((D.cmd D.entry).macro (c:=c)).initial
  action s x b a :=
    let ps := (finProdFinEquiv (m:=K) (n:=size C)).symm s
    driveAction D ps.1 ps.2 x b a

def driveStart {C K c n : ℕ} (D : Driver C K c) (p : Fin K) (i : Fin (n+2)) (j : ℕ)
    (t : ℕ → Symbol) : Config (K*size C) n :=
  mapConfig (drivePC p) (active (ready (D.cmd p).src (D.cmd p).flag) i j t)

/-- Specification of the single controller instruction after the
command's bounded first exit. A bad input move really rejects. -/
def driveResume {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (p : Fin K) (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin c) :
    Config (K*size C) n :=
  match D.branch p f (readInput input i) a with
  | .next q d =>
    match move d i with
    | none => some none
    | some i' => driveStart D q i' (b+1) t
  | .accept => none
  | .reject => some none

theorem inside_step {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (p : Fin K) (s : Config (size C) n) (a : Fin c) (hs : atExit (exit (C:=C)) s=false) :
    step (drive D) input (mapConfig (drivePC p) s) a =
      mapConfig (drivePC p) (step (D.cmd p).macro input s a) := by
  rcases s with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  have hflag : doneFlag (C:=C) s=none := by
    change (doneFlag (C:=C) s).isSome=false at hs
    cases h : doneFlag (C:=C) s <;> simp [h] at hs ⊢
  simp only [step,drive,drivePC,Equiv.symm_apply_apply,mapConfig,driveAction,hflag]
  cases (D.cmd p).macro.action s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next v z di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj,drivePC]

theorem drive_internal {C K c n k : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (p : Fin K) {s t : Config (size C) n} {as : List (Fin c)}
    (h : FirstExit (D.cmd p).macro input (exit (C:=C)) s as t)
    (hs : BoundedTrace (D.cmd p).macro input k s as) :
    read (step (drive D) input) (mapConfig (drivePC p) s) as=mapConfig (drivePC p) t ∧
      BoundedTrace (drive D) input k (mapConfig (drivePC p) s) as := by
  induction h with
  | done _ => exact ⟨rfl,.nil (by simpa using hs.initial_head_le)⟩
  | @more s a as u hh _ ih =>
    cases hs with
    | cons hhead ht =>
      obtain ⟨hr,hb⟩ := ih ht
      have he := inside_step D input p s a hh
      refine ⟨?_,.cons (by simpa using hhead) ?_⟩
      · rw [read_cons,he,hr]
      · rwa [he]

theorem drive_switch {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (p : Fin K) (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin c) :
    step (drive D) input (mapConfig (drivePC p) (active (done f) i b t)) a =
      driveResume D input p f i b t a := by
  simp only [step,drive,drivePC,Equiv.symm_apply_apply,mapConfig,active,driveAction,flag_done,driveResume]
  cases h : D.branch p f (readInput input i) a with
  | accept => rfl
  | reject => rfl
  | next q d =>
    cases hi : move d i <;> simp [hi,moveNat,driveStart,mapConfig,active,drivePC,Command.macro,program,
      Counter.put_same]

theorem resume_head {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (p : Fin K) (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin c) :
    head (driveResume D input p f i b t a)≤b+1 := by
  unfold driveResume
  split
  · rename_i q d _
    cases hi : move d i
    · simp [hi,head]
    · simp only [hi]; exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- One real dispatcher invocation, including the single branch
instruction. Its terminal state is the exact specified successor,
and its work-space bound suffices for the *entire* prefix. -/
theorem drive_command {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (p : Fin K) (a : Fin c) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) :
    let q := (D.cmd p).effect ws
    ∃ (as : List (Fin c)) (u : ℕ → Symbol), as.length≤4*(C*ws.length)+3 ∧
      BoundedTrace (drive D) input (b+1+C*ws.length) (driveStart D p i (b+1) t) as ∧
      read (step (drive D) input) (driveStart D p i (b+1) t) as=driveResume D input p q.1 i b u a ∧
      Rows u (b+1) q.2 ∧ (∀ x, x≤b ∨ b+C*ws.length<x → u x=t x) := by
  let op := D.cmd p
  obtain ⟨as,u,ha,hfirst,hspace,hrows,hout⟩ := bank_first_exit op.mode op.src op.dst op.flag a input i b t ws hl hw hm
  obtain ⟨hread,htrace⟩ := drive_internal D input p hfirst hspace
  change read (step (drive D) input) (driveStart D p i (b+1) t) as=_ at hread
  change BoundedTrace (drive D) input _ (driveStart D p i (b+1) t) as at htrace
  let f := (op.effect ws).1
  have hswitch := drive_switch D input p f i b u a
  refine ⟨as++[a],u,?_,htrace.append ?_,?_,hrows,hout⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · rw [hread]
    apply BoundedTrace.cons (by change b≤ _; omega)
    change BoundedTrace (drive D) input _ (step (drive D) input (mapConfig (drivePC p)
      (active (done f) i b u)) a) []
    rw [hswitch]
    exact .nil ((resume_head D input p f i b u a).trans (by omega))
  · rw [read_append,hread,read_cons]
    change read (step (drive D) input) (step (drive D) input (mapConfig (drivePC p)
      (active (done f) i b u)) a) []=_
    rw [hswitch,read_nil]

end P11.Complexity.WorkTape.TwoTrack.Wide
