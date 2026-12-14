import P13.PhysicalCounting.TwoTrackCommandLoop
import P13.LogspaceRuntime.IndexedMachine

/-! Link a single looping tape table to an indexed semantic program.
A relation represents the live indexed state, not its history. The
proof obligations are local to a command invocation, including
converse soundness for the arbitrary low-level choice sequences. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop

open P11.FixedTyping.LabelledGraph
open P11.Complexity.IndexedMachine

def Call {K Q F c n : ℕ} (D : Driver K Q F c) (input : Fin n → Bool) (k : ℕ)
    (p : Fin K) (s : Config Q n) (result : Result K Q n) (cost : ℕ) : Prop :=
  ∃ t w a, FirstExit (D.cmd p) input (D.exit p) s w t ∧
    BoundedTrace (D.cmd p) input k s w ∧ resume D input p t a=result ∧ w.length+1=cost

structure Refines {X A : Type*} {K Q F c n : ℕ}
    (D : Driver K Q F c) (input : Fin n → Bool) (k : ℕ) (code : Code X A Unit)
    (charge : X → ℕ) where
  state : X → Fin K → Config Q n → Prop
  noDirect : ∀ {x p s w}, state x p s → BeforeExit (D.cmd p) input (D.exit p) s w none → False
  soundHalt : ∀ {x p s m}, state x p s → Call D input k p s .accept m →
    ∃ a, code x a=some (.inr ())
  soundStep : ∀ {x p s q u m}, state x p s → Call D input k p s (.regular q u) m →
    ∃ a y, code x a=some (.inl y) ∧ state y q u
  completeHalt : ∀ {x p s a}, state x p s → code x a=some (.inr ()) →
    ∃ m, Call D input k p s .accept m ∧ m≤charge x
  completeStep : ∀ {x p s a y}, state x p s → code x a=some (.inl y) →
    ∃ q u m, Call D input k p s (.regular q u) m ∧ m≤charge x ∧ state y q u

theorem Refines.sound {X A : Type*} {K Q F c n k : ℕ}
    {D : Driver K Q F c} {input : Fin n → Bool} {code : Code X A Unit} {charge : X → ℕ}
    (R : Refines D input k code charge) {x : X} {p : Fin K} {s : Config Q n}
    (hs : R.state x p s) (h : AcceptRun D input k p s) : Run code x () := by
  induction h generalizing x with
  | direct hd _ => exact (R.noDirect hs hd).elim
  | final h ht hr =>
    obtain ⟨a,ha⟩ := R.soundHalt hs ⟨_,_,_,h,ht,hr,rfl⟩
    exact .halt (a:=a) ha
  | next h ht hr _ ih =>
    obtain ⟨a,y,ha,hy⟩ := R.soundStep hs ⟨_,_,_,h,ht,hr,rfl⟩
    exact .step (a:=a) ha (ih hy)

theorem Refines.complete {X A : Type*} {K Q F c n k : ℕ}
    {D : Driver K Q F c} {input : Fin n → Bool} {code : Code X A Unit} {charge : X → ℕ}
    (R : Refines D input k code charge) {x : X} {p : Fin K} {s : Config Q n}
    (hs : R.state x p s) (h : Run code x ()) : AcceptRun D input k p s := by
  generalize hr : (() : Unit)=v at h
  clear hr
  induction h generalizing p s with
  | @halt x a r h =>
    cases r
    obtain ⟨_,⟨_,_,_,hf,ht,hr,_⟩,_⟩ := R.completeHalt hs h
    exact .final hf ht hr
  | step h _ ih =>
    obtain ⟨_,_,_,⟨_,_,_,hf,ht,hr,_⟩,_,hu⟩ := R.completeStep hs h
    exact .next hf ht hr (ih hu)

theorem Refines.compiled_iff {X A : Type*} {K Q F c n k : ℕ}
    {D : Driver K Q F c} {input : Fin n → Bool} {code : Code X A Unit} {charge : X → ℕ}
    (R : Refines D input k code charge) {x : X} {p : Fin K} {s : Config Q n}
    (hs : R.state x p s) :
    let M := compile (program D)
    let u := encode (mapConfig (pc p) s)
    (∃ w, Within M input (2*k+1) u w ∧ read (unboundedStep M input) u w=none) ↔
      Run code x () := by
  dsimp only
  exact (compiled_driver_iff (k:=k) D input p s).trans ⟨R.sound hs,R.complete hs⟩

/-- Gas is measured in virtual tape steps, not only abstract
controller transitions. The charge is permitted to depend on the
represented state, e.g. on its requested input offset. -/
inductive Charged {X A : Type*} (code : Code X A Unit) (charge : X → ℕ) : X → ℕ → Prop
  | halt {x a} : code x a=some (.inr ()) → Charged code charge x (charge x)
  | step {x y a r} : code x a=some (.inl y) → Charged code charge y r →
      Charged code charge x (charge x+r)


private theorem Call.replay {K Q F c n k : ℕ} {D : Driver K Q F c} {input : Fin n → Bool}
    {p : Fin K} {s : Config Q n} {result : Result K Q n} {m : ℕ}
    (h : Call D input k p s result m) (hk : head result.lower≤k) :
    ∃ w, w.length=m ∧ BoundedTrace (program D) input k (mapConfig (pc p) s) w ∧
      read (step (program D) input) (mapConfig (pc p) s) w=result.lower := by
  obtain ⟨t,w,a,h,hs,he,hlen⟩ := h
  obtain ⟨hr,ht⟩ := lift_prefix D input p h.before hs
  have hx := returned_step D input p t a h.at_end
  rw [he] at hx
  refine ⟨w++[a],by simpa using hlen,ht.append ?_,?_⟩
  · rw [hr]
    apply BoundedTrace.cons
    · rw [←hr]; exact last_head ht
    · rw [hx]; exact .nil hk
  · rw [read_append,hr,read_cons,hx,read_nil]

private theorem Refines.charged_replay {X A : Type*} {K Q F c n k : ℕ}
    {D : Driver K Q F c} {input : Fin n → Bool} {code : Code X A Unit} {charge : X → ℕ}
    (R : Refines D input k code charge) {x : X} {p : Fin K} {s : Config Q n} {m : ℕ}
    (hs : R.state x p s) (h : Charged code charge x m) :
    ∃ w, w.length≤m ∧ BoundedTrace (program D) input k (mapConfig (pc p) s) w ∧
      read (step (program D) input) (mapConfig (pc p) s) w=none := by
  induction h generalizing p s with
  | halt he =>
    obtain ⟨f,hf,hcap⟩ := R.completeHalt hs he
    obtain ⟨w,hw,htrace,hread⟩ := hf.replay (by exact Nat.zero_le k)
    exact ⟨w,hw.le.trans hcap,htrace,hread⟩
  | step he _ ih =>
    obtain ⟨q,t,f,hf,hcap,ht⟩ := R.completeStep hs he
    obtain ⟨v,hv,hs',hr'⟩ := ih ht
    obtain ⟨w,hw,htrace,hread⟩ := hf.replay hs'.initial_head_le
    refine ⟨w++v,?_,htrace.append (hread.symm ▸ hs'),?_⟩
    · rw [List.length_append,hw]
      exact Nat.add_le_add hcap hv
    · rw [read_append,hread]; exact hr'

theorem Refines.compiled_charged {X A : Type*} {K Q F c n k : ℕ}
    {D : Driver K Q F c} {input : Fin n → Bool} {code : Code X A Unit} {charge : X → ℕ}
    (R : Refines D input k code charge) {x : X} {p : Fin K} {s : Config Q n} {m : ℕ}
    (hs : R.state x p s) (h : Charged code charge x m) :
    let M := compile (program D)
    let u := encode (mapConfig (pc p) s)
    ∃ w, w.length≤4*m ∧ Within M input (2*k+1) u w ∧ read (unboundedStep M input) u w=none := by
  obtain ⟨w,hw,hsp,hr⟩ := R.charged_replay hs h
  exact ⟨expand w,by rw [Counter.expand_length]; omega,hsp.expand,by rw [read_expand,hr]; rfl⟩

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
