import P13.PhysicalCounting.TwoTrackCommandLoop
import P13.PhysicalWriteOnlyOutput

/-! Compose locally verified deterministic packets even when the
handoff itself is nondeterministic. This is an all-front space
theorem, not merely a bound on accepting witnesses. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop
open P11.FixedTyping.LabelledGraph
open WriteOnlyOutput

theorem forced_prefix {q c n cap : ℕ} {M : Source q c} {x : Fin n→Bool}
    {exit : Fin q→Bool} {s u : Config q n} {as : List (Fin c)}
    (hE : FirstExit M x exit s as u) (hB : BoundedTrace M x cap s as)
    (hBlind : ∀ p a d,step M x p a=step M x p d) :
    ∀ bs : List (Fin c), bs.length≤as.length →
      let r := read (step M x) s bs
      BeforeExit M x exit s bs r ∧ BoundedTrace M x cap s bs ∧ (bs.length=as.length → r=u) := by
  induction hE with
  | done =>
    intro bs hs
    have he : bs=[] := List.length_eq_zero_iff.mp (by simpa using hs)
    subst bs
    exact ⟨.nil _,hB,fun _ => rfl⟩
  | @more s a as u he hFirst ih =>
    cases hB with
    | cons hs hB =>
      intro bs hl
      cases bs with
      | nil => exact ⟨.nil _,.nil hs,by simp⟩
      | cons b bs =>
        obtain ⟨hPre,hLimit,hLast⟩ := ih hB bs (by simpa using hl)
        have hStep := hBlind s b a
        refine ⟨.cons he ?_,.cons hs (hStep.symm ▸ hLimit),?_⟩
        · simpa only [read_cons,hStep] using hPre
        · intro hSame
          rw [read_cons,hStep]
          exact hLast (by simpa using hSame)

def ReturnSafe {K Q n : ℕ} (P : Fin K → Config Q n → Prop) : Result K Q n→Prop
  | .regular p s => P p s
  | _ => True

def LocallyBounded {K Q F c n : ℕ} (D : Driver K Q F c) (x : Fin n→Bool) (cap : ℕ)
    (P : Fin K → Config Q n → Prop) : Prop :=
  ∀ p s, P p s →
    ∃ u as, FirstExit (D.cmd p) x (D.exit p) s as u ∧ BoundedTrace (D.cmd p) x cap s as ∧
      (∀ v a b,step (D.cmd p) x v a=step (D.cmd p) x v b) ∧
      ∀ a, ReturnSafe P (resume D x p u a)

private theorem halted_bounded {K Q F c n cap : ℕ} (D : Driver K Q F c) (x : Fin n→Bool)
    (as : List (Fin c)) :
    BoundedTrace (program D) x cap none as ∧ BoundedTrace (program D) x cap (some none) as := by
  induction as with
  | nil => exact ⟨.nil (Nat.zero_le _),.nil (Nat.zero_le _)⟩
  | cons a as ih => exact ⟨.cons (Nat.zero_le _) ih.1,.cons (Nat.zero_le _) ih.2⟩

theorem all_prefix_bounded {K Q F c n cap : ℕ} (D : Driver K Q F c)
    (x : Fin n→Bool) (P : Fin K→Config Q n→Prop)
    (hLocal : LocallyBounded D x cap P)
    (p : Fin K) (s : Config Q n) (hP : P p s) (bs : List (Fin c)) :
    BoundedTrace (program D) x cap (mapConfig (pc p) s) bs := by
  suffices H : ∀ l : ℕ, ∀ bs : List (Fin c), bs.length=l →
      ∀ p s, P p s → BoundedTrace (program D) x cap (mapConfig (pc p) s) bs from
    H bs.length bs rfl p s hP
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro bs hl p s hp
    obtain ⟨u,as,hE,hB,hBlind,hReturn⟩ := hLocal p s hp
    by_cases h : bs.length≤as.length
    · obtain ⟨hP,hS,_⟩ := forced_prefix hE hB hBlind bs h
      exact (lift_prefix D x p hP hS).2
    · let front := bs.take as.length
      let rest := bs.drop as.length
      have hLen : front.length=as.length := by simp [front,Nat.min_eq_left (by omega : as.length≤bs.length)]
      have hJoin : front++rest=bs := List.take_append_drop _ _
      have hShort : rest.length≤l := by simp [rest,← hl]
      obtain ⟨hpref,hbound,hLast⟩ := forced_prefix hE hB hBlind front hLen.le
      rw [hLast hLen] at hpref
      obtain ⟨hRead,hMain⟩ := lift_prefix D x p hpref hbound
      cases he : rest with
      | nil => exact (by simpa [he] using hJoin : front=bs) ▸ hMain
      | cons a tail =>
        have htail : tail.length<l := by rw [he] at hShort; simp at hShort; omega
        have hNext := returned_step D x p u a hE.at_end
        rw [←hJoin,he]
        refine BoundedTrace.append hMain ?_
        rw [hRead]
        apply BoundedTrace.cons
        · exact (by simpa [hRead] using (last_head hMain))
        · rw [hNext]
          have hGood := hReturn a
          cases hr : resume D x p u a with
          | accept => exact (halted_bounded D x tail).1
          | reject => exact (halted_bounded D x tail).2
          | regular q v =>
            rw [hr] at hGood
            exact ih tail.length htail tail rfl q v hGood

/-- Only a certified command handoff is allowed to emit. In
particular, the bit supplied by a simulation packet can be
attached once, irrespective of the time spent re-reading input. -/
def writerDriver {K Q F c : ℕ} (D : Driver K Q F c) (emit : Fin K → Fin F → Option Bool) :
    SourceWriter (K*Q) c where
  machine := program D
  emit q _ _ _ :=
    let p := (finProdFinEquiv (m:=K) (n:=Q)).symm q
    (D.returned p.1 p.2).bind (emit p.1)

theorem prefix_writer_silent {K Q F c n : ℕ} (D : Driver K Q F c)
    (emit : Fin K → Fin F → Option Bool) (x : Fin n→Bool) (p : Fin K)
    {s u : Config Q n} {as : List (Fin c)}
    (h : BeforeExit (D.cmd p) x (D.exit p) s as u) :
    emission (step (program D) x) ((writerDriver D emit).outputAt x) (mapConfig (pc p) s) as=[] := by
  induction h with
  | nil => rfl
  | @cons s a as u hf hb ih =>
    have hZero : (writerDriver D emit).outputAt x (mapConfig (pc p) s) a=none := by
      rcases s with _|(_|⟨q,i,j,t⟩)
      · rfl
      · rfl
      have hr : D.returned p q=none := by
        change (D.returned p q).isSome=false at hf
        cases he : D.returned p q <;> simp [he] at hf ⊢
      simp only [SourceWriter.outputAt,writerDriver,mapConfig,pc,Equiv.symm_apply_apply,hr,Option.none_bind]
    simp only [emission,hZero,Option.toList_none,List.nil_append]
    rw [not_returned_step D x p s a hf,ih]

theorem handoff_writer_bit {K Q F c n : ℕ} (D : Driver K Q F c)
    (emit : Fin K → Fin F → Option Bool) (x : Fin n→Bool)
    (p : Fin K) (r : Fin Q) (f : Fin F) (i : Fin (n+2)) (j : ℕ) (t : ℕ→Symbol) (a : Fin c)
    (he : D.returned p r=some f) :
    (writerDriver D emit).outputAt x (mapConfig (pc p) (some (some (r,i,j,t)))) a=emit p f := by
  simp only [SourceWriter.outputAt,writerDriver,mapConfig,pc,Equiv.symm_apply_apply,he,Option.some_bind]

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
