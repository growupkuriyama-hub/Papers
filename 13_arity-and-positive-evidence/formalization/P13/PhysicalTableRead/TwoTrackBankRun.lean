import P13.PhysicalTableRead.TwoTrackBankDriver

/-! Finite runs of the controller's semantic register operations
compile to bounded literal head motions. The abstract run does not
model addresses, work cells or cursor states. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker)

structure Snapshot (C K n : ℕ) where
  pc : Fin K
  inputHead : Fin (n+2)
  rows : List (Row C)

def nextLive {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool)
    (s : Snapshot C K n) (a : Fin c) : Option (Snapshot C K n) :=
  let q := (D.cmd s.pc).effect s.rows
  match D.branch s.pc q.1 (readInput input s.inputHead) a with
  | .next p d => (move d s.inputHead).map (fun i => ⟨p,i,q.2⟩)
  | _ => none

inductive LiveRun {C K c n : ℕ} (D : Driver C K c) (input : Fin n → Bool) :
    Snapshot C K n → List (Fin c) → Snapshot C K n → Prop
  | nil (s) : LiveRun D input s [] s
  | cons {s t u a w} : nextLive D input s a=some t → LiveRun D input t w u →
      LiveRun D input s (a::w) u

theorem next_spec {C K c n : ℕ} {D : Driver C K c} {input : Fin n → Bool}
    {s t : Snapshot C K n} {a : Fin c} (h : nextLive D input s a=some t) :
    ∃ d, D.branch s.pc ((D.cmd s.pc).effect s.rows).1 (readInput input s.inputHead) a =
      .next t.pc d ∧ move d s.inputHead=some t.inputHead ∧
      t.rows=((D.cmd s.pc).effect s.rows).2 := by
  simp only [nextLive] at h
  split at h
  · rename_i p d he
    cases hm : move d s.inputHead with
    | none => simp [hm] at h
    | some i =>
      simp only [hm,Option.map_some,Option.some.injEq] at h
      have h' := Option.some.inj (show some (⟨p,i,((D.cmd s.pc).effect s.rows).2⟩ : Snapshot C K n)=some t from h)
      subst t
      exact ⟨d,he,hm,rfl⟩
  · contradiction

theorem LiveRun.width {C K c n : ℕ} {D : Driver C K c} {input : Fin n → Bool}
    {s t : Snapshot C K n} {as : List (Fin c)} (h : LiveRun D input s as t) :
    t.rows.length=s.rows.length := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_,_,_,he⟩ := next_spec h
    rw [ih,he]
    exact eval_length ..

theorem LiveRun.replay {C K c n : ℕ} {D : Driver C K c} {input : Fin n → Bool}
    {s t : Snapshot C K n} {choices : List (Fin c)} (h : LiveRun D input s choices t)
    (b : ℕ) (tape : ℕ → Symbol)
    (hl : tape b=marker) (hw : Rows tape (b+1) s.rows) (hm : tape (b+1+C*s.rows.length)=marker) :
    ∃ (as : List (Fin c)) (u : ℕ → Symbol),
      as.length≤choices.length*(4*(C*s.rows.length)+3) ∧
      BoundedTrace (drive D) input (b+1+C*s.rows.length) (driveStart D s.pc s.inputHead (b+1) tape) as ∧
      read (step (drive D) input) (driveStart D s.pc s.inputHead (b+1) tape) as=
        driveStart D t.pc t.inputHead (b+1) u ∧
      Rows u (b+1) t.rows ∧ (∀ x, x≤b ∨ b+C*s.rows.length<x → u x=tape x) := by
  induction h generalizing tape with
  | nil s =>
    refine ⟨[],tape,by simp,.nil ?_,rfl,hw,fun _ _ => rfl⟩
    change b+1≤b+1+C*s.rows.length
    omega
  | @cons s t u a w hs _ ih =>
    obtain ⟨d,he,hi,ht⟩ := next_spec hs
    have hlen : t.rows.length=s.rows.length := by rw [ht]; exact eval_length ..
    obtain ⟨as,p,ha,hsp,hr,hw₁,hf₁⟩ :=
      drive_command D input s.pc a s.inputHead b tape s.rows hl hw hm
    change read (step (drive D) input) (driveStart D s.pc s.inputHead (b+1) tape) as=
      driveResume D input s.pc ((D.cmd s.pc).effect s.rows).1 s.inputHead b p a at hr
    rw [driveResume,he] at hr
    simp only [hi] at hr
    have htape : p b=marker := (hf₁ b (.inl le_rfl)).trans hl
    have hright : p (b+1+C*t.rows.length)=marker := by rw [hlen,hf₁ _ (.inr (by omega)),hm]
    have hrows : Rows p (b+1) t.rows := ht.symm ▸ hw₁
    obtain ⟨bs,q,hb,hsp',hr',hw',hf'⟩ := ih p htape hrows hright
    rw [hlen] at hb hsp' hf'
    refine ⟨as++bs,q,?_,hsp.append (hr.symm ▸ hsp'),?_,hw',?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm as.length bs.length ▸ Nat.add_le_add hb ha
    · rw [read_append,hr,hr']
    · intro x hx
      exact (hf' x hx).trans (hf₁ x hx)

/-- Literal binary replay of any finite, still-live command run. The
same workspace is reused and bounded at every prefix, even over
backward jumps in the command graph. -/
theorem LiveRun.compiled {C K c n : ℕ} {D : Driver C K c} {input : Fin n → Bool}
    {s t : Snapshot C K n} {choices : List (Fin c)} (h : LiveRun D input s choices t)
    (b : ℕ) (tape : ℕ → Symbol)
    (hl : tape b=marker) (hw : Rows tape (b+1) s.rows) (hm : tape (b+1+C*s.rows.length)=marker) :
    ∃ (as : List (Fin c)) (u : ℕ → Symbol),
      as.length≤4*(choices.length*(4*(C*s.rows.length)+3)) ∧
      Within (compile (drive D)) input (2*(b+1+C*s.rows.length)+1)
        (encode (driveStart D s.pc s.inputHead (b+1) tape)) as ∧
      read (unboundedStep (compile (drive D)) input)
        (encode (driveStart D s.pc s.inputHead (b+1) tape)) as=
        encode (driveStart D t.pc t.inputHead (b+1) u) ∧
      Rows u (b+1) t.rows ∧ (∀ x, x≤b ∨ b+C*s.rows.length<x → u x=tape x) := by
  obtain ⟨as,u,hf,hs,hr,hu,ho⟩ := h.replay b tape hl hw hm
  refine ⟨expand as,u,?_,hs.expand,?_,hu,ho⟩
  · rw [Counter.expand_length]; exact Nat.mul_le_mul_left _ hf
  · rw [read_expand,hr]

end P11.Complexity.WorkTape.TwoTrack.Wide
