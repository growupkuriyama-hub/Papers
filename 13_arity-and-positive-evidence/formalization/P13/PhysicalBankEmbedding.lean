import P13.PhysicalDivMod

/-! A command proved on a small bank runs on any injectively selected
columns of a larger bank. This is a physical replay result, not a
RAM renaming assumption. Live columns outside the selected set
are retained throughout the abstract execution and at return. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker)

def smallRows {C E : ℕ} (select : Fin C↪Fin E) (ws : List (Row E)) : List (Row C) :=
  ws.map (fun w => w ∘ select)

theorem smallRows_length {C E : ℕ} (select : Fin C↪Fin E) (ws : List (Row E)) :
    (smallRows select ws).length=ws.length := List.length_map ..

theorem select_column {C E : ℕ} (select : Fin C↪Fin E) (ws : List (Row E)) (i : Fin C) :
    column i (smallRows select ws)=column (select i) ws := by simp [column,smallRows,List.map_map]

def liftCommand {C E : ℕ} (select : Fin C↪Fin E) (op : Command C) : Command E :=
  ⟨op.mode,select op.src,select op.dst,op.flag⟩

def liftDriver {C E K c : ℕ} (select : Fin C↪Fin E) (D : Driver C K c) : Driver E K c :=
  ⟨liftCommand select ∘ D.cmd,D.entry,D.branch⟩

def project {C E K n : ℕ} (select : Fin C↪Fin E) (s : Snapshot E K n) : Snapshot C K n :=
  ⟨s.pc,s.inputHead,smallRows select s.rows⟩

private theorem restrict_write {C E : ℕ} (select : Fin C↪Fin E) (p : Fin C) (v : Bool) (w : Row E) :
    writeCol (select p) v w ∘ select=writeCol p v (w ∘ select) := by
  funext k
  simp only [Function.comp_apply,writeCol,select.injective.eq_iff]

theorem evaluate_lift_project {C E : ℕ} (select : Fin C↪Fin E) (mode : Register.Mode)
    (src dst : Fin C) (f : Bool) (ws : List (Row E)) :
    Prod.map id (smallRows select) (evaluate mode (select src) (select dst) f ws) =
      evaluate mode src dst f (smallRows select ws) := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    let r := Register.cell mode f (w (select src)) (w (select dst))
    let h := ih r.1
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change smallRows select (evaluate mode (select src) (select dst) r.1 ws).2 =
      (evaluate mode src dst r.1 (smallRows select ws)).2 at h2
    apply Prod.ext
    · exact h1
    · change (writeCol (select dst) r.2 w ∘ select)::smallRows select
        (evaluate mode (select src) (select dst) r.1 ws).2 =
      writeCol dst r.2 (w ∘ select)::(evaluate mode src dst r.1 (smallRows select ws)).2
      rw [restrict_write,h2]

theorem liftCommand_effect {C E : ℕ} (select : Fin C↪Fin E) (op : Command C) (ws : List (Row E)) :
    Prod.map id (smallRows select) ((liftCommand select op).effect ws)=op.effect (smallRows select ws) :=
  evaluate_lift_project _ _ _ _ _ _

theorem lift_nextLive {C E K c n : ℕ} (select : Fin C↪Fin E) (D : Driver C K c)
    (x : Fin n→Bool) (s : Snapshot E K n) (a : Fin c) :
    (nextLive (liftDriver select D) x s a).map (project select)=nextLive D x (project select s) a := by
  have h := liftCommand_effect select (D.cmd s.pc) s.rows
  have h1 : ((liftCommand select (D.cmd s.pc)).effect s.rows).1=
      ((D.cmd s.pc).effect (smallRows select s.rows)).1 := congrArg Prod.fst h
  have h2 : smallRows select ((liftCommand select (D.cmd s.pc)).effect s.rows).2=
      ((D.cmd s.pc).effect (smallRows select s.rows)).2 := congrArg Prod.snd h
  simp only [nextLive,liftDriver,Function.comp_apply,project,h1]
  split
  · cases hm : move _ s.inputHead <;> simp [hm,project,h2]
  · rfl

theorem lift_until {C E K c n : ℕ} (select : Fin C↪Fin E) (D : Driver C K c)
    (x : Fin n→Bool) (stop : Fin K→Bool) {s u : Snapshot C K n} {as : List (Fin c)}
    (H : Until D x stop s as u) (S : Snapshot E K n) (hS : project select S=s) :
    ∃ U,Until (liftDriver select D) x stop S as U ∧ project select U=u ∧
      (∀ k : Fin E,k∉Set.range select → column k U.rows=column k S.rows) := by
  induction H generalizing S with
  | @done s h =>
    have hpc : S.pc=s.pc := congrArg Snapshot.pc hS
    exact ⟨S,.done (hpc.symm ▸ h),hS,fun _ _ => rfl⟩
  | @more s t u' a ws hStop hNext _ ih =>
    have hpc : S.pc=s.pc := congrArg Snapshot.pc hS
    have hLink := lift_nextLive select D x S a
    rw [hS,hNext] at hLink
    cases ht : nextLive (liftDriver select D) x S a with
    | none => simp [ht] at hLink
    | some ST =>
      have hProj : project select ST=t := by rw [ht] at hLink; exact Option.some.inj hLink
      obtain ⟨U,hRun,hU,hSame⟩ := ih ST hProj
      obtain ⟨_,_,_,hRows⟩ := next_spec ht
      refine ⟨U,.more (hpc.symm ▸ hStop) ht hRun,hU,fun p hp => (hSame p hp).trans ?_⟩
      rw [hRows]
      apply other_column
      intro he
      exact hp ⟨(D.cmd S.pc).dst,he.symm⟩

/-- Compile any verified small-bank run on a larger fixed bank.
The finite live-control state and all-prefix bound are unchanged
except for the explicit physical row width E. -/
theorem compiled_lift_until {C E K c n : ℕ} (select : Fin C↪Fin E) (D : Driver C K c)
    (x : Fin n→Bool) (stop : Fin K→Bool) {s u : Snapshot C K n} {as : List (Fin c)}
    (H : Until D x stop s as u) (S : Snapshot E K n) (hS : project select S=s)
    (b : ℕ) (t : ℕ→Symbol) (hl : t b=marker) (hw : Rows t (b+1) S.rows)
    (hr : t (b+1+E*S.rows.length)=marker) :
    let M := drive (liftDriver select D)
    let start := encode (driveStart (liftDriver select D) S.pc S.inputHead (b+1) t)
    ∃ (ys : List (Fin c)) (v : ℕ→Symbol) (U : Snapshot E K n),
      ys.length≤4*(as.length*(4*(E*S.rows.length)+3)) ∧
      Within (compile M) x (2*(b+1+E*S.rows.length)+1) start ys ∧
      read (unboundedStep (compile M) x) start ys =
        encode (driveStart (liftDriver select D) U.pc U.inputHead (b+1) v) ∧
      Rows v (b+1) U.rows ∧ U.rows.length=S.rows.length ∧ project select U=u ∧
      (∀ k : Fin E,k∉Set.range select → column k U.rows=column k S.rows) ∧
      (∀ j,j≤b ∨ b+E*S.rows.length<j → v j=t j) := by
  obtain ⟨U,hRun,hProj,hSaved⟩ := lift_until select D x stop H S hS
  obtain ⟨ys,v,hLen,hSpace,hRead,hRows,hFrame⟩ := hRun.live.replay b t hl hw hr
  refine ⟨expand ys,v,U,?_,hSpace.expand,?_,hRows,hRun.live.width,hProj,hSaved,hFrame⟩
  · rw [Counter.expand_length]
    exact Nat.mul_le_mul_left _ hLen
  · rw [read_expand,hRead]

end P13.Diagnostics.Indexed.PhysicalAdapter
