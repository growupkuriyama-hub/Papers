import P13.PhysicalTableRead.TwoTrackBoundedLink
import P13.PhysicalInputRead.TwoTrackCounter

/-! A re-entrant dispatcher for fixed finite-control tape commands.
Only a command's first exit transfers to the controller. A controller
change can move either head at most one cell, and never copies a tape.
The converse decomposes arbitrary accepting physical choices into
exactly these command invocations, including backward jumps. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop

open P11.FixedTyping.LabelledGraph

inductive Jump (K : ℕ) where
  | next (q : Fin K) (di dj : Direction)
  | accept
  | reject

structure Driver (K Q F c : ℕ) where
  cmd : Fin K → Source Q c
  entry : Fin K
  returned : Fin K → Fin Q → Option (Fin F)
  branch : Fin K → Fin F → InputSymbol → Symbol → Fin c → Jump K

def pc {K Q : ℕ} (p : Fin K) (s : Fin Q) : Fin (K*Q) := finProdFinEquiv (p,s)

def Driver.exit {K Q F c : ℕ} (D : Driver K Q F c) (p : Fin K) (s : Fin Q) : Bool :=
  (D.returned p s).isSome

def dispatch {K Q F c : ℕ} (D : Driver K Q F c) (p : Fin K) (s : Fin Q)
    (x : InputSymbol) (t : Symbol) (a : Fin c) : Op (K*Q) :=
  match D.returned p s with
  | none => mapOp (pc p) ((D.cmd p).action s x t a)
  | some f =>
    match D.branch p f x t a with
    | .next v di dj => .next (pc v (D.cmd v).initial) t di dj
    | .accept => .accept
    | .reject => .reject

def program {K Q F c : ℕ} (D : Driver K Q F c) : Source (K*Q) c where
  initial := pc D.entry (D.cmd D.entry).initial
  action u x t a :=
    let ps := (finProdFinEquiv (m:=K) (n:=Q)).symm u
    dispatch D ps.1 ps.2 x t a

inductive Result (K Q n : ℕ) where
  | regular (next : Fin K) (state : Config Q n)
  | accept
  | reject

def Result.lower {K Q n : ℕ} : Result K Q n → Config (K*Q) n
  | .regular p s => mapConfig (pc p) s
  | .accept => none
  | .reject => some none

def resume {K Q F c n : ℕ} (D : Driver K Q F c) (input : Fin n → Bool)
    (p : Fin K) (s : Config Q n) (a : Fin c) : Result K Q n :=
  match s with
  | some (some (u,i,j,t)) =>
    match D.returned p u with
    | none => .reject
    | some f =>
      match D.branch p f (readInput input i) (t j) a with
      | .next v di dj =>
        match move di i,moveNat dj j with
        | some i',some j' => .regular v (some (some ((D.cmd v).initial,i',j',t)))
        | _,_ => .reject
      | .accept => .accept
      | .reject => .reject
  | _ => .reject

theorem not_returned_step {K Q F c n : ℕ} (D : Driver K Q F c) (input : Fin n → Bool)
    (p : Fin K) (s : Config Q n) (a : Fin c) (he : atExit (D.exit p) s=false) :
    step (program D) input (mapConfig (pc p) s) a=mapConfig (pc p) (step (D.cmd p) input s a) := by
  rcases s with _ | (_ | ⟨u,i,j,t⟩)
  · rfl
  · rfl
  have hr : D.returned p u=none := by
    change (D.returned p u).isSome=false at he
    cases h : D.returned p u <;> simp [h] at he ⊢
  simp only [step,program,mapConfig,pc,Equiv.symm_apply_apply,dispatch,hr]
  cases (D.cmd p).action u (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next v w di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj,pc]

theorem returned_step {K Q F c n : ℕ} (D : Driver K Q F c) (input : Fin n → Bool)
    (p : Fin K) (s : Config Q n) (a : Fin c) (he : atExit (D.exit p) s=true) :
    step (program D) input (mapConfig (pc p) s) a=(resume D input p s a).lower := by
  rcases s with _ | (_ | ⟨u,i,j,t⟩)
  · cases he
  · cases he
  cases hr : D.returned p u with
  | none => simp [atExit,Driver.exit,hr] at he
  | some f =>
    simp only [step,program,pc,mapConfig,Equiv.symm_apply_apply,dispatch,resume,hr]
    cases D.branch p f (readInput input i) (t j) a with
    | accept => rfl
    | reject => rfl
    | next v di dj =>
      cases hi : move di i <;> cases hj : moveNat dj j <;>
        simp [hi,hj,Result.lower,mapConfig,pc,Counter.put_same]

theorem lift_prefix {K Q F c n k : ℕ} (D : Driver K Q F c) (input : Fin n → Bool)
    (p : Fin K) {s t : Config Q n} {w : List (Fin c)}
    (h : BeforeExit (D.cmd p) input (D.exit p) s w t)
    (hs : BoundedTrace (D.cmd p) input k s w) :
    read (step (program D) input) (mapConfig (pc p) s) w=mapConfig (pc p) t ∧
      BoundedTrace (program D) input k (mapConfig (pc p) s) w := by
  induction h with
  | nil => exact ⟨rfl,.nil (by simpa using hs.initial_head_le)⟩
  | @cons s a w t he _ ih =>
    cases hs with
    | cons hp hs =>
      obtain ⟨hr,hb⟩ := ih hs
      have hl := not_returned_step D input p s a he
      exact ⟨by rw [read_cons,hl,hr],.cons (by simpa using hp) (by rwa [hl])⟩

/-- A complete accepting run viewed at command boundaries. The finite
controller cannot use any hidden, unmetered access to tape cells:
its only observations are read at the two physical heads. -/
inductive AcceptRun {K Q F c n : ℕ} (D : Driver K Q F c) (input : Fin n → Bool) (k : ℕ) :
    Fin K → Config Q n → Prop
  | direct {p s w} : BeforeExit (D.cmd p) input (D.exit p) s w none →
      BoundedTrace (D.cmd p) input k s w → AcceptRun D input k p s
  | final {p s t w a} : FirstExit (D.cmd p) input (D.exit p) s w t →
      BoundedTrace (D.cmd p) input k s w → resume D input p t a=.accept → AcceptRun D input k p s
  | next {p s t w a q u} : FirstExit (D.cmd p) input (D.exit p) s w t →
      BoundedTrace (D.cmd p) input k s w → resume D input p t a=.regular q u →
      AcceptRun D input k q u → AcceptRun D input k p s

private theorem step_back {K Q F c n k : ℕ} {D : Driver K Q F c} {input : Fin n → Bool}
    {p : Fin K} {s : Config Q n} {a : Fin c} (hf : atExit (D.exit p) s=false) (hs : head s≤k)
    (h : AcceptRun D input k p (step (D.cmd p) input s a)) : AcceptRun D input k p s := by
  cases h with
  | direct h hw => exact .direct (.cons hf h) (.cons hs hw)
  | final h hw he => exact .final (.more hf h) (.cons hs hw) he
  | next h hw he ht => exact .next (.more hf h) (.cons hs hw) he ht

private theorem read_reject {q c n : ℕ} (M : Source q c) (input : Fin n → Bool) (w : List (Fin c)) :
    read (step M input) (some none) w=some none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem extract {K Q F c n k : ℕ} (D : Driver K Q F c) (input : Fin n → Bool)
    (p : Fin K) (s : Config Q n) (w : List (Fin c))
    (hs : BoundedTrace (program D) input k (mapConfig (pc p) s) w)
    (hh : read (step (program D) input) (mapConfig (pc p) s) w=none) :
    AcceptRun D input k p s := by
  induction w generalizing p s with
  | nil =>
    have he : s=none := (mapConfig_none (pc p) s).mp hh
    exact .direct (he ▸ BeforeExit.nil s) (.nil (by simpa using hs.initial_head_le))
  | cons a w ih =>
    cases hs with
    | cons hs htail =>
      rw [read_cons] at hh
      have hk : head s≤k := by simpa using hs
      cases hx : atExit (D.exit p) s with
      | false =>
        rw [not_returned_step D input p s a hx] at hh htail
        exact step_back hx hk (ih p _ htail hh)
      | true =>
        rw [returned_step D input p s a hx] at hh htail
        cases he : resume D input p s a with
        | regular q u =>
          rw [he] at hh htail
          exact .next (.done hx) (.nil hk) he (ih q u htail hh)
        | accept => exact .final (.done hx) (.nil hk) he
        | reject => rw [he,Result.lower,read_reject] at hh; cases hh

theorem last_head {q c n k : ℕ} {M : Source q c} {input : Fin n → Bool}
    {s : Config q n} {w : List (Fin c)} (h : BoundedTrace M input k s w) :
    head (read (step M input) s w)≤k := by
  induction h with
  | nil hs => exact hs
  | cons _ _ ih => exact ih

private theorem replay {K Q F c n k : ℕ} {D : Driver K Q F c} {input : Fin n → Bool}
    {p : Fin K} {s : Config Q n} (h : AcceptRun D input k p s) :
    ∃ w, BoundedTrace (program D) input k (mapConfig (pc p) s) w ∧
      read (step (program D) input) (mapConfig (pc p) s) w=none := by
  induction h with
  | direct h hs =>
    obtain ⟨hr,ht⟩ := lift_prefix D input _ h hs
    exact ⟨_,ht,hr⟩
  | @final p s t w a h hs he =>
    obtain ⟨hr,ht⟩ := lift_prefix D input p h.before hs
    have hx := returned_step D input p t a h.at_end
    rw [he] at hx
    refine ⟨w++[a],ht.append ?_,?_⟩
    · rw [hr]
      apply BoundedTrace.cons
      · rw [←hr]; exact last_head ht
      · rw [hx]; exact .nil (Nat.zero_le _)
    · rw [read_append,hr,read_cons,hx]; rfl
  | @next p s t w a q u h hs he _ ih =>
    obtain ⟨z,hz,hacc⟩ := ih
    obtain ⟨hr,ht⟩ := lift_prefix D input p h.before hs
    have hx := returned_step D input p t a h.at_end
    rw [he] at hx
    refine ⟨w++a::z,ht.append ?_,?_⟩
    · rw [hr]
      apply BoundedTrace.cons
      · rw [←hr]; exact last_head ht
      · rw [hx]; exact hz
    · rw [read_append,hr,read_cons,hx]; exact hacc

/-- A bounded accepting physical trace exists precisely when the
logical controller has an accepting run through its certified first
exits. No bound on the number of loop traversals is imposed here. -/
theorem compiled_driver_iff {K Q F c n k : ℕ} (D : Driver K Q F c) (input : Fin n → Bool)
    (p : Fin K) (s : Config Q n) :
    let M := compile (program D)
    let u := encode (mapConfig (pc p) s)
    (∃ w, Within M input (2*k+1) u w ∧ read (unboundedStep M input) u w=none) ↔
      AcceptRun D input k p s := by
  dsimp only
  rw [bounded_compile_from_iff]
  exact ⟨fun ⟨w,hs,h⟩ => extract D input p s w hs h,replay⟩

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
