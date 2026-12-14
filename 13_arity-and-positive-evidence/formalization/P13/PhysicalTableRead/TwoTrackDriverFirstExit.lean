import P13.PhysicalTableRead.TwoTrackBankRun

/-! A stopping node of the abstract controller can be used as the
exact handoff of the physical loop. No microphase in another node
can accidentally trigger the caller. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker)

def nodeExit {C K : ℕ} (stop : Fin K → Bool) (s : Fin (K*size C)) : Bool :=
  stop ((finProdFinEquiv (m:=K) (n:=size C)).symm s).1

@[simp] theorem exit_at_node {C K : ℕ} (stop : Fin K → Bool) (p : Fin K) (s : Fin (size C)) :
    nodeExit stop (drivePC p s)=stop p := by simp [nodeExit,drivePC]

private theorem node_false {C K n : ℕ} (stop : Fin K → Bool) (p : Fin K) (hp : stop p=false)
    (s : Config (size C) n) : atExit (nodeExit stop) (mapConfig (drivePC p) s)=false := by
  rcases s with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  simp [atExit,mapConfig,hp]

private theorem command_before {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (stop : Fin K → Bool) (p : Fin K) (hp : stop p=false)
    {s t : Config (size C) n} {as : List (Fin c)}
    (h : FirstExit (D.cmd p).macro input (exit (C:=C)) s as t) :
    BeforeExit (drive D) input (nodeExit stop) (mapConfig (drivePC p) s) as (mapConfig (drivePC p) t) := by
  induction h with
  | done _ => exact .nil _
  | @more s a as t hh _ ih =>
    apply BeforeExit.cons (node_false stop p hp s)
    rwa [inside_step D input p s a hh]

private theorem before_append {q c n : ℕ} {m : Source q c} {input : Fin n → Bool}
    {exit : Fin q → Bool} {p s t : Config q n} {as bs : List (Fin c)}
    (ha : BeforeExit m input exit p as s) (hb : BeforeExit m input exit s bs t) :
    BeforeExit m input exit p (as++bs) t := by
  induction ha with
  | nil => exact hb
  | cons hp _ ih => exact .cons hp (ih hb)

theorem drive_command_before {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (stop : Fin K → Bool) (p : Fin K) (hp : stop p=false) (a : Fin c) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (ws : List (Row C))
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hm : t (b+1+C*ws.length)=marker) :
    let q := (D.cmd p).effect ws
    ∃ (as : List (Fin c)) (u : ℕ → Symbol), as.length≤4*(C*ws.length)+3 ∧
      BoundedTrace (drive D) input (b+1+C*ws.length) (driveStart D p i (b+1) t) as ∧
      BeforeExit (drive D) input (nodeExit stop) (driveStart D p i (b+1) t) as
        (driveResume D input p q.1 i b u a) ∧
      Rows u (b+1) q.2 ∧ (∀ x, x≤b ∨ b+C*ws.length<x → u x=t x) := by
  let op := D.cmd p
  obtain ⟨as,u,ha,hfirst,hspace,hrows,hout⟩ := bank_first_exit op.mode op.src op.dst op.flag a input i b t ws hl hw hm
  obtain ⟨hread,htrace⟩ := drive_internal D input p hfirst hspace
  let f := (op.effect ws).1
  have hswitch := drive_switch D input p f i b u a
  have hb := command_before D input stop p hp hfirst
  have hc : BeforeExit (drive D) input (nodeExit stop)
      (mapConfig (drivePC p) (active (done f) i b u)) [a] (driveResume D input p f i b u a) := by
    apply BeforeExit.cons (node_false stop p hp _)
    rw [hswitch]
    exact .nil _
  refine ⟨as++[a],u,?_,htrace.append ?_,?_,hrows,hout⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · rw [hread]
    apply BoundedTrace.cons (by change b≤ _; omega)
    change BoundedTrace (drive D) input _ (step (drive D) input (mapConfig (drivePC p)
      (active (done f) i b u)) a) []
    rw [hswitch]
    exact .nil ((resume_head D input p f i b u a).trans (by omega))
  · exact before_append hb hc

/-- An abstract run which stops exactly on first entering a specified
node. All intermediate live steps are justified by the register
semantics, not by the physical program's return alone. -/
inductive Until {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool) (stop : Fin K → Bool) :
    Snapshot C K n → List (Fin c) → Snapshot C K n → Prop
  | done {s} : stop s.pc=true → Until D input stop s [] s
  | more {s t u a w} : stop s.pc=false → nextLive D input s a=some t → Until D input stop t w u →
      Until D input stop s (a::w) u

theorem Until.live {C K c n : ℕ} {D : Driver C K c} {input : Fin n → Bool} {stop : Fin K → Bool}
    {s t : Snapshot C K n} {w : List (Fin c)} (h : Until D input stop s w t) : LiveRun D input s w t := by
  induction h with
  | done => exact .nil _
  | more _ hs _ ih => exact .cons hs ih

private theorem before_first {q c n : ℕ} {M : Source q c} {input : Fin n → Bool}
    {exit : Fin q → Bool} {p t u : Config q n} {as bs : List (Fin c)}
    (ha : BeforeExit M input exit p as t) (hb : FirstExit M input exit t bs u) :
    FirstExit M input exit p (as++bs) u := by
  induction ha with
  | nil => exact hb
  | cons hp _ ih => exact .more hp (ih hb)

theorem Until.replay {C K c n : ℕ} {D : Driver C K c} {input : Fin n → Bool} {stop : Fin K → Bool}
    {s t : Snapshot C K n} {choices : List (Fin c)} (h : Until D input stop s choices t)
    (b : ℕ) (tape : ℕ → Symbol)
    (hl : tape b=marker) (hw : Rows tape (b+1) s.rows) (hm : tape (b+1+C*s.rows.length)=marker) :
    ∃ (as : List (Fin c)) (u : ℕ → Symbol),
      as.length≤choices.length*(4*(C*s.rows.length)+3) ∧
      BoundedTrace (drive D) input (b+1+C*s.rows.length) (driveStart D s.pc s.inputHead (b+1) tape) as ∧
      FirstExit (drive D) input (nodeExit stop)
        (driveStart D s.pc s.inputHead (b+1) tape) as (driveStart D t.pc t.inputHead (b+1) u) ∧
      Rows u (b+1) t.rows ∧ (∀ x, x≤b ∨ b+C*s.rows.length<x → u x=tape x) := by
  induction h generalizing tape with
  | @done s he =>
    refine ⟨[],tape,by simp,.nil ?_,.done ?_,hw,fun _ _ => rfl⟩
    · change b+1≤b+1+C*s.rows.length
      omega
    · simp [driveStart,mapConfig,active,atExit,he]
  | @more s t u a w hp hs _ ih =>
    obtain ⟨d,he,hi,ht⟩ := next_spec hs
    have hlen : t.rows.length=s.rows.length := by rw [ht]; exact eval_length ..
    obtain ⟨as,p,ha,hsp,hr,hw₁,hf₁⟩ :=
      drive_command_before D input stop s.pc hp a s.inputHead b tape s.rows hl hw hm
    change BeforeExit (drive D) input (nodeExit stop)
      (driveStart D s.pc s.inputHead (b+1) tape) as
      (driveResume D input s.pc ((D.cmd s.pc).effect s.rows).1 s.inputHead b p a) at hr
    rw [driveResume,he] at hr
    simp only [hi] at hr
    have htape : p b=marker := (hf₁ b (.inl le_rfl)).trans hl
    have hright : p (b+1+C*t.rows.length)=marker := by rw [hlen,hf₁ _ (.inr (by omega)),hm]
    have hrows : Rows p (b+1) t.rows := ht.symm ▸ hw₁
    obtain ⟨bs,q,hb,hsp',hr',hw',hf'⟩ := ih p htape hrows hright
    rw [hlen] at hb hsp' hf'
    refine ⟨as++bs,q,?_,hsp.append (hr.replay.symm ▸ hsp'),before_first hr hr',hw',?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm as.length bs.length ▸ Nat.add_le_add hb ha
    · intro x hx
      exact (hf' x hx).trans (hf₁ x hx)

end P11.Complexity.WorkTape.TwoTrack.Wide
