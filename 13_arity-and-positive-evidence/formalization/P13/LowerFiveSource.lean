import P13.LowerFiveCode
import P11.WitnessedPeriods
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.ByContra

/-! The native five-letter source parser for the padded lower bound
in Paper 13. Its stack/weight proof adapts the frozen P11 parser;
unlike that parser, an opening is never also a closing letter. -/
namespace P13.Lower.SourceParser

inductive Symbol where
  | task : ℕ → Symbol
  | closeFull : ℕ → Symbol
  | closeReduced : ℕ → Symbol
  deriving DecidableEq, Repr

def next : Source → List Symbol → Option (List Symbol)
  | .leaf, .task 0 :: z => some z
  | .full, .task (i+1) :: z => some (.task i :: .task i :: .closeFull (i+1) :: z)
  | .reduced, .task (i+1) :: z => some (.task i :: .closeReduced (i+1) :: z)
  | .closeFull, .closeFull _ :: z => some z
  | .closeReduced, .closeReduced _ :: z => some z
  | _, _ => none

def run : List Source → List Symbol → Option (List Symbol)
  | [], z => some z
  | a :: w, z => (next a z).bind (run w)

theorem run_append (u v : List Source) (z : List Symbol) :
    run (u ++ v) z = (run u z).bind (run v) := by
  induction u generalizing z with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append, run]
    cases h : next a z <;> simp [ih]

def Symbol.weight : Symbol → ℕ
  | .task i => 4^i
  | .closeFull _ | .closeReduced _ => 1

def weight (z : List Symbol) : ℕ := (z.map Symbol.weight).sum

theorem next_weight {a : Source} {z z' : List Symbol} (h : next a z = some z') :
    weight z' < weight z := by
  cases z with
  | nil => cases a <;> simp [next] at h
  | cons x z =>
    cases x with
    | task i =>
      cases i with
      | zero =>
        cases a <;> simp [next] at h
        subst z'
        simp [weight, Symbol.weight]
      | succ i =>
        cases a <;> simp [next] at h
        all_goals
          subst z'
          have hp : 0 < (4:ℕ)^i := Nat.pow_pos (by decide)
          simp only [weight, Symbol.weight, List.map_cons, List.sum_cons, pow_succ]
          omega
    | closeFull i =>
      cases a <;> simp [next] at h
      subst z'
      simp [weight, Symbol.weight]
    | closeReduced i =>
      cases a <;> simp [next] at h
      subst z'
      simp [weight, Symbol.weight]

theorem run_weight {w : List Source} {z z' : List Symbol} (h : run w z = some z') :
    weight z' ≤ weight z := by
  induction w generalizing z z' with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst z'
    exact le_rfl
  | cons a w ih =>
    cases hn : next a z with
    | none => simp [run, hn] at h
    | some y =>
      have he : run w y = some z' := by simpa [run, hn] using h
      exact (ih he).trans (next_weight hn).le

theorem run_weight_strict {w : List Source} {z z' : List Symbol} (hne : w ≠ [])
    (h : run w z = some z') : weight z' < weight z := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a w =>
    cases hn : next a z with
    | none => simp [run, hn] at h
    | some y =>
      have he : run w y = some z' := by simpa [run, hn] using h
      exact lt_of_le_of_lt (run_weight he) (next_weight hn)

inductive Frames : ℕ → ℕ → List Symbol → Prop where
  | nil {j} : Frames j j []
  | double {j n z} : Frames (j+1) n z → Frames j n (.task j :: .closeFull (j+1) :: z)
  | full {j n z} : Frames (j+1) n z → Frames j n (.closeFull (j+1) :: z)
  | reduced {j n z} : Frames (j+1) n z → Frames j n (.closeReduced (j+1) :: z)

inductive Shape (n : ℕ) : List Symbol → Prop where
  | nil : Shape n []
  | task {j z} : Frames j n z → Shape n (.task j :: z)
  | full {j z} : Frames (j+1) n z → Shape n (.closeFull (j+1) :: z)
  | reduced {j z} : Frames (j+1) n z → Shape n (.closeReduced (j+1) :: z)

theorem Frames.expose {j n : ℕ} {z : List Symbol} (h : Frames j n z) : Shape n z := by
  cases h with
  | nil => exact .nil
  | double h => exact .task (.full h)
  | full h => exact .full h
  | reduced h => exact .reduced h

theorem next_shape {n : ℕ} {a : Source} {z z' : List Symbol} (h : Shape n z)
    (he : next a z = some z') : Shape n z' := by
  cases h with
  | nil => cases a <;> simp [next] at he
  | @task j z h =>
    cases j with
    | zero =>
      cases a <;> simp [next] at he
      exact he ▸ h.expose
    | succ j =>
      cases a <;> simp [next] at he
      · exact he ▸ Shape.task (Frames.double h)
      · exact he ▸ Shape.task (Frames.reduced h)
  | full h =>
    cases a <;> simp [next] at he
    exact he ▸ h.expose
  | reduced h =>
    cases a <;> simp [next] at he
    exact he ▸ h.expose

theorem run_shape {n : ℕ} {w : List Source} {z z' : List Symbol} (h : Shape n z)
    (he : run w z = some z') : Shape n z' := by
  induction w generalizing z z' with
  | nil =>
    simp only [run, Option.some.injEq] at he
    exact he ▸ h
  | cons a w ih =>
    cases hn : next a z with
    | none => simp [run, hn] at he
    | some y => exact ih (next_shape h hn) (by simpa [run, hn] using he)

theorem reachable_shape {n : ℕ} {u : List Source} {z : List Symbol}
    (h : run u [.task n] = some z) : Shape n z := run_shape (.task .nil) h

def floor (n : ℕ) : List Symbol → ℕ
  | [] => n
  | .task j :: _ => j
  | .closeFull j :: _ | .closeReduced j :: _ => j-1

def undo (n : ℕ) : Source → List Symbol → List Symbol
  | .leaf, z => .task 0 :: z
  | .full, .task j :: .task _ :: .closeFull _ :: z => .task (j+1) :: z
  | .closeFull, z => .closeFull (floor n z) :: z
  | .reduced, .task j :: .closeReduced _ :: z => .task (j+1) :: z
  | .closeReduced, z => .closeReduced (floor n z) :: z
  | .full, z | .reduced, z => z

theorem undo_pop_full {j n : ℕ} {z : List Symbol} (h : Frames j n z) :
    undo n .closeFull z = .closeFull j :: z := by cases h <;> simp [undo, floor]

theorem undo_pop_reduced {j n : ℕ} {z : List Symbol} (h : Frames j n z) :
    undo n .closeReduced z = .closeReduced j :: z := by cases h <;> simp [undo, floor]

theorem undo_next {n : ℕ} {a : Source} {z z' : List Symbol} (h : Shape n z)
    (he : next a z = some z') : undo n a z' = z := by
  cases h with
  | nil => cases a <;> simp [next] at he
  | @task j z h =>
    cases j with
    | zero => cases a <;> simp [next] at he; exact he ▸ rfl
    | succ j => cases a <;> simp [next] at he <;> exact he ▸ rfl
  | full h =>
    cases a <;> simp [next] at he
    exact he ▸ undo_pop_full h
  | reduced h =>
    cases a <;> simp [next] at he
    exact he ▸ undo_pop_reduced h

theorem run_injective_on_shape {n : ℕ} {w : List Source} {x y z : List Symbol}
    (hx : Shape n x) (hy : Shape n y) (h₁ : run w x = some z)
    (h₂ : run w y = some z) : x = y := by
  induction w generalizing x y z with
  | nil =>
    simp only [run, Option.some.injEq] at h₁ h₂
    exact h₁.trans h₂.symm
  | cons a w ih =>
    cases ex : next a x with
    | none => simp [run, ex] at h₁
    | some x' =>
      cases ey : next a y with
      | none => simp [run, ey] at h₂
      | some y' =>
        have h : x' = y' := ih (next_shape hx ex) (next_shape hy ey)
          (by simpa [run, ex] using h₁) (by simpa [run, ey] using h₂)
        exact (undo_next hx ex).symm.trans (h ▸ undo_next hy ey)

inductive SrcWord : ℕ → List Source → Prop where
  | leaf : SrcWord 0 [.leaf]
  | reduce {i v} : SrcWord i v → SrcWord (i+1) ([.reduced] ++ v ++ [.closeReduced])
  | full {i u v} : SrcWord i u → SrcWord i v → SrcWord (i+1) ([.full] ++ u ++ v ++ [.closeFull])

theorem SrcWord.pop {i : ℕ} {w : List Source} (h : SrcWord i w) (z : List Symbol) :
    run w (.task i :: z) = some z := by
  induction h generalizing z with
  | leaf => rfl
  | reduce _ ih =>
    rw [run_append, run_append]
    simp [run, next, ih]
  | full _ _ ihu ihv =>
    rw [run_append, run_append, run_append]
    simp [run, next, ihu, ihv]

private theorem full_next_task {n i : ℕ} {z a : List Symbol} (h : Shape n z)
    (hn : next .full z = some (.task i :: a)) : ∃ v, z = .task (i+1) :: v := by
  cases h with
  | nil => simp [next] at hn
  | @task j tail h =>
    cases j with
    | zero => simp [next] at hn
    | succ j =>
      simp only [next,Option.some.injEq,List.cons.injEq,Symbol.task.injEq] at hn
      exact ⟨tail,by rw [hn.1]⟩
  | full _ => simp [next] at hn
  | reduced _ => simp [next] at hn

private theorem reduced_next_task {n i : ℕ} {z a : List Symbol} (h : Shape n z)
    (hn : next .reduced z = some (.task i :: a)) : ∃ v, z = .task (i+1) :: v := by
  cases h with
  | nil => simp [next] at hn
  | @task j tail h =>
    cases j with
    | zero => simp [next] at hn
    | succ j =>
      simp only [next,Option.some.injEq,List.cons.injEq,Symbol.task.injEq] at hn
      exact ⟨tail,by rw [hn.1]⟩
  | full _ => simp [next] at hn
  | reduced _ => simp [next] at hn

private theorem run_reduced_form (u : List Source) (z : List Symbol) :
    run ([.reduced] ++ u ++ [.closeReduced]) z =
      (next .reduced z).bind (fun x => (run u x).bind (next .closeReduced)) := by
  simp [run_append, run, Option.bind_assoc]

private theorem run_full_form (u v : List Source) (z : List Symbol) :
    run ([.full] ++ u ++ v ++ [.closeFull]) z =
      (next .full z).bind (fun x => (run u x).bind (fun y => (run v y).bind (next .closeFull))) := by
  simp [run_append, run, Option.bind_assoc]

private theorem bind_some {P Q : Type*} {x : Option P} {f : P → Option Q} {y : Q}
    (h : x.bind f = some y) : ∃ u, x = some u ∧ f u = some y := by
  cases x with
  | none => simp at h
  | some x => exact ⟨x, rfl, h⟩

/-- A complete task word can run only on its own task symbol. -/
theorem SrcWord.domain_on_shape {n i : ℕ} {w : List Source} (h : SrcWord i w)
    {z z' : List Symbol} (hz : Shape n z) (he : run w z = some z') :
    ∃ tail, z = .task i :: tail := by
  induction h generalizing z z' with
  | leaf =>
    cases z with
    | nil => simp [run, next] at he
    | cons a tail =>
      cases a with
      | task j =>
        cases j with
        | zero => exact ⟨tail, rfl⟩
        | succ j => simp [run, next] at he
      | closeFull j => simp [run, next] at he
      | closeReduced j => simp [run, next] at he
  | @reduce i u hu ih =>
    rw [run_reduced_form] at he
    obtain ⟨x, hx, H⟩ := bind_some he
    obtain ⟨y, hy, H⟩ := bind_some H
    obtain ⟨tail, rfl⟩ := ih (next_shape hz hx) hy
    exact reduced_next_task hz hx
  | @full i u v hu hv ihu ihv =>
    rw [run_full_form] at he
    obtain ⟨x, hx, H⟩ := bind_some he
    obtain ⟨y, hy, H⟩ := bind_some H
    obtain ⟨k, hk, _⟩ := bind_some H
    obtain ⟨tail, rfl⟩ := ihu (next_shape hz hx) hy
    exact full_next_task hz hx

theorem SrcWord.action_on_shape {n i : ℕ} {w : List Source} (h : SrcWord i w)
    {z z' : List Symbol} (hz : Shape n z) : run w z = some z' ↔ z = .task i :: z' := by
  constructor
  · intro he
    obtain ⟨v, rfl⟩ := h.domain_on_shape hz he
    rw [h.pop] at he
    cases he
    rfl
  · rintro rfl
    exact h.pop z'

/-- Before the task completes, its own closing marker is still above
the exterior stack, unless execution has not begun. -/
inductive Progress (i : ℕ) (z : List Symbol) :
    List Source → List Symbol → Prop where
  | waiting : Progress i z [] (.task i :: z)
  | complete {u v q} : SrcWord i u → run v z = some q → Progress i z (u ++ v) q
  | insideFull {v q} (p : List Symbol) :
      q = p ++ .closeFull i :: z → Progress i z (.full :: v) q
  | insideReduced {v q} (p : List Symbol) :
      q = p ++ .closeReduced i :: z → Progress i z (.reduced :: v) q

theorem task_progress {i : ℕ} {w : List Source} {z q : List Symbol}
    (he : run w (.task i :: z) = some q) : Progress i z w q := by
  induction i generalizing w z q with
  | zero =>
    cases w with
    | nil =>
      simp only [run, Option.some.injEq] at he
      exact he ▸ .waiting
    | cons a v =>
      cases a with
      | leaf => exact .complete SrcWord.leaf (by simpa [run, next] using he)
      | full => simp [run, next] at he
      | reduced | closeFull | closeReduced => simp [run, next] at he
  | succ i ih =>
    cases w with
    | nil =>
      simp only [run, Option.some.injEq] at he
      exact he ▸ .waiting
    | cons a w =>
      cases a with
      | leaf | closeFull | closeReduced => simp [run, next] at he
      | full =>
        have h₁ : run w (.task i :: .task i :: .closeFull (i+1) :: z) = some q :=
          by simpa [run, next] using he
        cases ih h₁ with
        | waiting => exact .insideFull [.task i, .task i] rfl
        | insideFull p hp =>
          exact .insideFull (p ++ [.closeFull i, .task i]) (by simpa using hp)
        | insideReduced p hp =>
          exact .insideFull (p ++ [.closeReduced i, .task i]) (by simpa using hp)
        | @complete u v _ hu hv =>
          cases ih hv with
          | waiting => exact .insideFull [.task i] rfl
          | insideFull p hp => exact .insideFull (p ++ [.closeFull i]) (by simpa using hp)
          | insideReduced p hp => exact .insideFull (p ++ [.closeReduced i]) (by simpa using hp)
          | @complete v r _ hv₀ hr =>
            cases r with
            | nil =>
              simp only [run, Option.some.injEq] at hr
              exact .insideFull [] hr.symm
            | cons b r =>
              cases b with
              | leaf | full | reduced | closeReduced => simp [run, next] at hr
              | closeFull =>
                have h := Progress.complete (SrcWord.full hu hv₀)
                  (show run r z = some q by simpa [run, next] using hr)
                simpa [List.append_assoc] using h
      | reduced =>
        have h₁ : run w (.task i :: .closeReduced (i+1) :: z) = some q :=
          by simpa [run, next] using he
        cases ih h₁ with
        | waiting => exact .insideReduced [.task i] rfl
        | insideFull p hp => exact .insideReduced (p ++ [.closeFull i]) (by simpa using hp)
        | insideReduced p hp => exact .insideReduced (p ++ [.closeReduced i]) (by simpa using hp)
        | @complete u v _ hu hv =>
          cases v with
          | nil =>
            simp only [run, Option.some.injEq] at hv
            exact .insideReduced [] hv.symm
          | cons b r =>
            cases b with
            | leaf | full | reduced | closeFull => simp [run, next] at hv
            | closeReduced =>
              have h := Progress.complete (SrcWord.reduce hu)
                (show run r z = some q by simpa [run, next] using hv)
              simpa [List.append_assoc] using h

theorem run_empty_stack {w : List Source} {q : List Symbol} (h : run w [] = some q) :
    w = [] ∧ q = [] := by
  cases w with
  | nil => exact ⟨rfl, (Option.some.inj h).symm⟩
  | cons a w => cases a <;> simp [run, next] at h

theorem source_language {n : ℕ} {w : List Source} :
    run w [.task n] = some [] ↔ SrcWord n w := by
  constructor
  · intro h
    have h' := task_progress h
    cases h' with
    | complete hw hrun =>
      obtain ⟨rfl, _⟩ := run_empty_stack hrun
      simpa using hw
    | insideFull p hp => simp at hp
    | insideReduced p hp => simp at hp
  · exact fun h => h.pop []

private theorem weight_le_of_run {v : List Source} {z q : List Symbol}
    (h : run v z = some q) : weight q ≤ weight z := run_weight h

private theorem marker_weight (p z : List Symbol) (a : Symbol) (ha : a.weight = 1) :
    weight z < weight (p ++ a :: z) := by
  simp only [weight, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ha]
  omega

private theorem markers_apart (p r z : List Symbol) (i : ℕ) :
    p ++ .closeFull i :: z ≠ r ++ .closeReduced i :: z := by
  intro he
  have h : p ++ [.closeFull i] = r ++ [.closeReduced i] :=
    List.append_left_injective z (by simpa [List.append_assoc] using he)
  have h' := congrArg List.getLast? h
  simp at h'

structure Crossed (i : ℕ) (z q : List Symbol) (w : List Source) : Prop where
  exists_split : ∃ u v, w = u ++ v ∧ SrcWord i u ∧ run v z = some q

private theorem full_reduced_cross (i : ℕ) {u v : List Source} {z q : List Symbol}
    (hu : run (.full :: u) (.task (i+1) :: z) = some q)
    (hv : run (.reduced :: v) (.task (i+1) :: z) = some q) :
    Crossed (i+1) z q (.full :: u) ∧ Crossed (i+1) z q (.reduced :: v) := by
  have h₁ := task_progress hu
  have h₂ := task_progress hv
  generalize eu : (Source.full :: u) = u' at h₁
  generalize ev : (Source.reduced :: v) = v' at h₂
  cases h₁ with
  | waiting => cases eu
  | insideReduced p hp => cases eu
  | complete hw ht =>
    cases h₂ with
    | waiting => cases ev
    | insideFull p hp => cases ev
    | complete hv ht' => exact ⟨⟨_, _, rfl, hw, ht⟩, ⟨_, _, rfl, hv, ht'⟩⟩
    | insideReduced p hp =>
      exact False.elim ((not_lt_of_ge (weight_le_of_run ht)) (hp.symm ▸ marker_weight p z _ rfl))
  | insideFull p hp =>
    cases h₂ with
    | waiting => cases ev
    | insideFull r hr => cases ev
    | complete hw ht =>
      exact False.elim ((not_lt_of_ge (weight_le_of_run ht)) (hp.symm ▸ marker_weight p z _ rfl))
    | insideReduced r hr => exact False.elim (markers_apart p r z _ (hp.symm.trans hr))

private theorem different_first_cross {a b : Source} (hab : a ≠ b)
    {u v : List Source} {z q : List Symbol}
    (hu : run (a :: u) z = some q) (hv : run (b :: v) z = some q) :
    ∃ i tail, z = .task (i+1) :: tail ∧
      Crossed (i+1) tail q (a :: u) ∧ Crossed (i+1) tail q (b :: v) := by
  cases z with
  | nil => exact False.elim (List.cons_ne_nil _ _ (run_empty_stack hu).1)
  | cons sym tail =>
    cases sym with
    | task i =>
      cases i with
      | zero => cases a <;> cases b <;> simp_all [run, next]
      | succ i =>
        cases a <;> cases b
        all_goals try (exfalso; exact hab rfl)
        all_goals try (simp [run, next] at hu; done)
        all_goals try (simp [run, next] at hv; done)
        · exact ⟨i, tail, rfl, full_reduced_cross i hu hv⟩
        · exact ⟨i, tail, rfl, (full_reduced_cross i hv hu).symm⟩
    | closeFull i => cases a <;> cases b <;> simp_all [run, next]
    | closeReduced i => cases a <;> cases b <;> simp_all [run, next]

def Varied (w : List Source) : Prop := 3≤w.length ∧ ∃ a ∈ w, ∃ b ∈ w, a ≠ b

theorem SrcWord.has_leaf {i : ℕ} {w : List Source} (h : SrcWord i w) : .leaf ∈ w := by
  induction h <;> simp [*]

theorem SrcWord.varied {i : ℕ} {w : List Source} (h : SrcWord (i+1) w) : Varied w := by
  cases h with
  | reduce h =>
    have hl := List.length_pos_of_mem h.has_leaf
    refine ⟨?_,.reduced,by simp,.leaf,by simp [h.has_leaf],by decide⟩
    simp only [List.length_append,List.length_singleton]
    omega
  | full h _ =>
    have hl := List.length_pos_of_mem h.has_leaf
    refine ⟨?_,.full,by simp,.leaf,by simp [h.has_leaf],by decide⟩
    simp only [List.length_append,List.length_singleton]
    omega

theorem SrcWord.nonempty {i : ℕ} {w : List Source} (h : SrcWord i w) : w ≠ [] := by
  intro he
  simpa [he] using h.has_leaf

private theorem varied_append {u : List Source} (h : Varied u) (v : List Source) :
    Varied (u ++ v) := by
  obtain ⟨hl,a,ha,b,hb,hne⟩ := h
  exact ⟨hl.trans (by rw [List.length_append]; exact Nat.le_add_right ..),a,List.mem_append_left _ ha,b,List.mem_append_left _ hb,hne⟩

private theorem varied_cons {u : List Source} (h : Varied u) (a : Source) :
    Varied (a :: u) := by
  obtain ⟨hl,x,hx,y,hy,hne⟩ := h
  exact ⟨hl.trans (Nat.le_succ _),x,List.mem_cons_of_mem _ hx,y,List.mem_cons_of_mem _ hy,hne⟩

def SameAction (n : ℕ) (u v : List Source) : Prop :=
  ∀ z, Shape n z → run u z = run v z

theorem SrcWord.same_action {n i : ℕ} {u v : List Source} (hu : SrcWord i u) (hv : SrcWord i v) :
    SameAction n u v := by
  intro z hz
  cases huRun : run u z with
  | none =>
    cases hvRun : run v z with
    | none => rfl
    | some x =>
      have he := (hu.action_on_shape hz).mpr ((hv.action_on_shape hz).mp hvRun)
      rw [he] at huRun
      cases huRun
  | some x => exact ((hv.action_on_shape hz).mpr ((hu.action_on_shape hz).mp huRun)).symm

theorem common_endpoints {n : ℕ} (u v : List Source) {z q : List Symbol} (hz : Shape n z)
    (hu : run u z = some q) (hv : run v z = some q) :
    SameAction n u v ∧ (u = v ∨ Varied u ∧ Varied v) := by
  cases u with
  | nil =>
    simp only [run, Option.some.injEq] at hu
    have he : v = [] := by
      by_contra hn
      exact (Nat.lt_irrefl _) (hu ▸ run_weight_strict hn hv)
    subst v
    exact ⟨fun _ _ => rfl, .inl rfl⟩
  | cons a u =>
    cases v with
    | nil =>
      simp only [run, Option.some.injEq] at hv
      exact False.elim ((Nat.lt_irrefl _) (hv ▸ run_weight_strict (List.cons_ne_nil _ _) hu))
    | cons b v =>
      by_cases he : a = b
      · subst b
        cases hstep : next a z with
        | none => simp [run, hstep] at hu
        | some x =>
          obtain ⟨ih, h⟩ := common_endpoints u v (next_shape hz hstep)
            (by simpa [run, hstep] using hu) (by simpa [run, hstep] using hv)
          refine ⟨?_, h.elim (fun e => .inl (congrArg (List.cons a) e))
            (fun ⟨hu, hv⟩ => .inr ⟨varied_cons hu a, varied_cons hv a⟩)⟩
          intro s hs
          simp only [run]
          cases hnext : next a s with
          | none => rfl
          | some x => exact ih x (next_shape hs hnext)
      · obtain ⟨i, tail, rfl, ⟨⟨u₁, u₂, eu, hu₁, hu₂⟩⟩, ⟨⟨v₁, v₂, ev, hv₁, hv₂⟩⟩⟩ :=
          different_first_cross he hu hv
        have htail : Shape n tail := run_shape hz (hu₁.pop tail)
        have hlen₁ : 0 < u₁.length := List.length_pos_iff.mpr hu₁.nonempty
        have hlen₂ : 0 < v₁.length := List.length_pos_iff.mpr hv₁.nonempty
        have hlenU := congrArg List.length eu
        have hlenV := congrArg List.length ev
        simp only [List.length_cons, List.length_append] at hlenU hlenV
        have ih := (common_endpoints u₂ v₂ htail hu₂ hv₂).1
        rw [eu, ev]
        refine ⟨?_, .inr ⟨varied_append hu₁.varied _, varied_append hv₁.varied _⟩⟩
        intro s hs
        rw [run_append, run_append, hu₁.same_action hv₁ s hs]
        cases hrun : run v₁ s with
        | none => rfl
        | some x => exact ih x (run_shape hs hrun)
termination_by u.length + v.length
decreasing_by all_goals (simp_all only [List.length_cons, List.length_append]; omega)

theorem sharing_context {n : ℕ} {u x y v : List Source}
    (hx : SrcWord n (u ++ x ++ v)) (hy : SrcWord n (u ++ y ++ v)) :
    SameAction n x y ∧ (x = y ∨ Varied x ∧ Varied y) := by
  have hx := source_language.mpr hx
  have hy := source_language.mpr hy
  simp only [run_append, Option.bind_assoc] at hx hy
  obtain ⟨z, h, hx'⟩ := bind_some hx
  rw [h] at hy
  simp only [Option.some_bind] at hy
  obtain ⟨q₁, ex, fx⟩ := bind_some hx'
  obtain ⟨q₂, ey, fy⟩ := bind_some hy
  have hz := reachable_shape h
  have he := run_injective_on_shape (run_shape hz ex) (run_shape hz ey) fx fy
  exact common_endpoints x y hz ex (he.symm ▸ ey)

theorem substitution {n : ℕ} {u x y v : List Source}
    (hx : SrcWord n (u ++ x ++ v)) (hy : SrcWord n (u ++ y ++ v))
    (p q : List Source) : SrcWord n (p ++ x ++ q) ↔ SrcWord n (p ++ y ++ q) := by
  have h := (sharing_context hx hy).1
  simp only [← source_language, run_append]
  cases hp : run p [.task n] with
  | none => rfl
  | some z => rw [Option.some_bind, Option.some_bind, h z (reachable_shape hp)]

/-- The exact source lemma, including the two length-three bounds
for distinct factors, and no positivity restriction on the cuts. -/
theorem source_substitution {n : ℕ} {u x y v : List Source}
    (hx : SrcWord n (u++x++v)) (hy : SrcWord n (u++y++v)) :
    (∀ p q : List Source, SrcWord n (p++x++q) ↔ SrcWord n (p++y++q)) ∧
    (x≠y → 3≤x.length ∧ 3≤y.length) := by
  refine ⟨substitution hx hy,?_⟩
  intro hne
  rcases (sharing_context hx hy).2 with h | ⟨h1,h2⟩
  · exact (hne h).elim
  · exact ⟨h1.1,h2.1⟩

theorem not_varied_replicate (m : ℕ) (a : Source) : ¬ Varied (List.replicate m a) := by
  rintro ⟨_,x,hx,y,hy,hxy⟩
  exact hxy ((List.eq_of_mem_replicate hx).trans (List.eq_of_mem_replicate hy).symm)

/-- Full source-factor lemma, phrased with lists as words. The
stronger 'varied' conclusion includes the empty and unary powers. -/
theorem reachable_word_factors {n : ℕ} {p u v : List Source} {z q : List Symbol}
    (hp : run p [.task n] = some z) (hu : run u z = some q) (hv : run v z = some q) :
    (∀ {r s}, run r [.task n] = some s → run u s = run v s) ∧
      ((∃ a m, u = List.replicate m a) ∨ (∃ a m, v = List.replicate m a) → u = v) := by
  obtain ⟨h, huve⟩ := common_endpoints u v (reachable_shape hp) hu hv
  refine ⟨fun hr => h _ (reachable_shape hr), ?_⟩
  intro hpow
  rcases huve with e | ⟨hu, hv⟩
  · exact e
  · rcases hpow with ⟨a, m, e⟩ | ⟨a, m, e⟩
    · exact (not_varied_replicate m a (e ▸ hu)).elim
    · exact (not_varied_replicate m a (e ▸ hv)).elim

def fullWord : ℕ → List Source
  | 0 => [.leaf]
  | i+1 => [.full] ++ fullWord i ++ fullWord i ++ [.closeFull]

theorem fullWord_mem (i : ℕ) : SrcWord i (fullWord i) := by
  induction i with
  | zero => exact .leaf
  | succ i ih => exact .full ih ih

theorem fullWord_no_reduced (i : ℕ) : .reduced ∉ fullWord i := by
  induction i with
  | zero => simp [fullWord]
  | succ i ih => simp [fullWord, ih]

theorem no_reduced_iff {i : ℕ} {w : List Source} (h : SrcWord i w) :
    .reduced ∉ w ↔ w = fullWord i := by
  refine ⟨?_, fun hw => hw.symm ▸ fullWord_no_reduced i⟩
  induction h with
  | leaf => simp [fullWord]
  | reduce h _ => simp
  | @full i u v hu hv ihu ihv =>
    intro h
    have hu' : .reduced ∉ u := fun he => h (by simp [he])
    have hv' : .reduced ∉ v := fun he => h (by simp [he])
    rw [ihu hu', ihv hv']
    rfl

theorem fullWord_length (i : ℕ) : (fullWord i).length = 3*2^i - 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
    simp only [fullWord, List.length_append, List.length_cons, List.length_nil, ih, pow_succ]
    omega

end P13.Lower.SourceParser
