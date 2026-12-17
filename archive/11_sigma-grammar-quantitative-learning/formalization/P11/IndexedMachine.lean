import Mathlib.Data.Nat.Basic

/-! Local control for indexed nondeterministic machines. Each step consumes one
label. A checked subroutine return can start the next iteration; accepting
runs do not retain the subroutine history. -/
namespace P11.Complexity.IndexedMachine

abbrev Code (S C R : Type*) := S → C → Option (S ⊕ R)

inductive Run {S C R : Type*} (code : Code S C R) : S → R → Prop
  | halt {s a r} : code s a = some (.inr r) → Run code s r
  | step {s a t r} : code s a = some (.inl t) → Run code t r → Run code s r

inductive Plan (S I R : Type*) where
  | reject
  | again (s : S)
  | invoke (i : I)
  | answer (r : R)

/-- The calling state is stored only while one subroutine invocation runs. -/
abbrev Frame (S I : Type*) := S ⊕ (S × I)

def driver {S I C R X : Type*} (call : Code I C X)
    (entry : S → C → Plan S I R) (resume : S → X → Option S) :
    Code (Frame S I) C R
  | .inl s, a =>
    match entry s a with
    | .reject => none
    | .again t => some (.inl (.inl t))
    | .invoke i => some (.inl (.inr (s,i)))
    | .answer r => some (.inr r)
  | .inr (s,i), a =>
    match call i a with
    | none => none
    | some (.inl j) => some (.inl (.inr (s,j)))
    | some (.inr x) => (resume s x).map (fun t => .inl (.inl t))

/-- A proof-only contract that hides the internal steps of calls. -/
inductive Iter {S I C R X : Type*} (call : Code I C X)
    (entry : S → C → Plan S I R) (resume : S → X → Option S) : S → R → Prop
  | answer {s a r} : entry s a = .answer r → Iter call entry resume s r
  | again {s a t r} : entry s a = .again t →
      Iter call entry resume t r → Iter call entry resume s r
  | invoke {s a i x t r} : entry s a = .invoke i → Run call i x →
      resume s x = some t → Iter call entry resume t r → Iter call entry resume s r

section
variable {S I C R X : Type*}
variable (call : Code I C X) (entry : S → C → Plan S I R) (resume : S → X → Option S)

private def Contract (s : Frame S I) (r : R) : Prop :=
  match s with
  | .inl s => Iter call entry resume s r
  | .inr (s,i) => ∃ x t, Run call i x ∧ resume s x = some t ∧ Iter call entry resume t r

private theorem sound {s r} (h : Run (driver call entry resume) s r) :
    Contract call entry resume s r := by
  induction h with
  | @halt s a r h =>
    cases s with
    | inl s =>
      cases he : entry s a <;> simp [driver,he] at h
      case answer x =>
        subst x
        exact Iter.answer he
    | inr si =>
      obtain ⟨s,i⟩ := si
      cases he : call i a with
      | none => simp [driver,he] at h
      | some v =>
        cases v with
        | inl j => simp [driver,he] at h
        | inr x => cases hr : resume s x <;> simp [driver,he,hr] at h
  | @step s a t r h _ ih =>
    cases s with
    | inl s =>
      cases he : entry s a <;> simp [driver,he] at h
      case again u =>
        subst t
        exact Iter.again he ih
      case invoke i =>
        subst t
        obtain ⟨x,t,hx,ht,hi⟩ := ih
        exact Iter.invoke he hx ht hi
    | inr si =>
      obtain ⟨s,i⟩ := si
      cases he : call i a with
      | none => simp [driver,he] at h
      | some v =>
        cases v with
        | inl j =>
          simp [driver,he] at h
          subst t
          obtain ⟨x,t,hx,ht,hi⟩ := ih
          exact ⟨x,t,Run.step he hx,ht,hi⟩
        | inr x =>
          cases hr : resume s x with
          | none => simp [driver,he,hr] at h
          | some u =>
            simp [driver,he,hr] at h
            subst t
            exact ⟨x,u,Run.halt he,hr,ih⟩

private theorem lift_call {s : S} {i : I} {x : X} {t : S} {r : R}
    (hx : Run call i x) (ht : resume s x = some t)
    (hr : Run (driver call entry resume) (.inl t) r) :
    Run (driver call entry resume) (.inr (s,i)) r := by
  induction hx with
  | @halt i a x h => exact Run.step (a:=a) (by simp [driver,h,ht]) hr
  | @step i a j x h _ ih => exact Run.step (a:=a) (by simp [driver,h]) (ih ht)

theorem driver_iff {s : S} {r : R} :
    Run (driver call entry resume) (.inl s) r ↔ Iter call entry resume s r := by
  constructor
  · exact sound call entry resume
  · intro h
    induction h with
    | @answer s a r h => exact Run.halt (a:=a) (by simp [driver,h])
    | @again s a t r he _ ih => exact Run.step (a:=a) (by simp [driver,he]) ih
    | @invoke s a i x t r he hx ht _ ih =>
      exact Run.step (a:=a) (by simp [driver,he]) (lift_call call entry resume hx ht ih)

end

section
variable {P S C R : Type*}

def paramCode (code : P → Code S C R) : Code (P × S) C R
  | (p,s), a =>
    match code p s a with
    | none => none
    | some (.inl t) => some (.inl (p,t))
    | some (.inr r) => some (.inr r)

private theorem param_sound (code : P → Code S C R) {s : P × S} {r : R}
    (h : Run (paramCode code) s r) : Run (code s.1) s.2 r := by
  induction h with
  | @halt s a r he =>
    obtain ⟨p,s⟩ := s
    cases h : code p s a with
    | none => simp [paramCode,h] at he
    | some v =>
      cases v with
      | inl t => simp [paramCode,h] at he
      | inr x =>
        simp [paramCode,h] at he
        subst x
        exact Run.halt h
  | @step s a t r he _ ih =>
    obtain ⟨p,s⟩ := s
    cases h : code p s a with
    | none => simp [paramCode,h] at he
    | some v =>
      cases v with
      | inl u =>
        simp [paramCode,h] at he
        subst t
        exact Run.step h ih
      | inr x => simp [paramCode,h] at he

theorem param_run_iff (code : P → Code S C R) (p : P) (s : S) (r : R) :
    Run (paramCode code) (p,s) r ↔ Run (code p) s r := by
  constructor
  · exact param_sound code
  · intro h
    induction h with
    | @halt s a r hh => exact Run.halt (a:=a) (by simp [paramCode,hh])
    | @step s a t r hh _ ih => exact Run.step (a:=a) (by simp [paramCode,hh]) ih

end

section
variable {S I C X R : Type*}

def thenCode (first : Code S C X) (start : X → I) (second : Code I C R) :
    Code (S ⊕ I) C R
  | .inl s, a =>
    match first s a with
    | none => none
    | some (.inl t) => some (.inl (.inl t))
    | some (.inr x) => some (.inl (.inr (start x)))
  | .inr i, a =>
    match second i a with
    | none => none
    | some (.inl j) => some (.inl (.inr j))
    | some (.inr r) => some (.inr r)

private theorem then_sound (first : Code S C X) (start : X → I) (second : Code I C R)
    {p : S ⊕ I} {r : R} (h : Run (thenCode first start second) p r) :
    match p with
    | .inl s => ∃ x, Run first s x ∧ Run second (start x) r
    | .inr i => Run second i r := by
  induction h with
  | @halt p a r h =>
    cases p with
    | inl s => cases he : first s a with
      | none => simp [thenCode,he] at h
      | some u => cases u <;> simp [thenCode,he] at h
    | inr i => cases he : second i a with
      | none => simp [thenCode,he] at h
      | some u => cases u with
        | inl j => simp [thenCode,he] at h
        | inr x =>
          simp [thenCode,he] at h
          subst x
          exact Run.halt he
  | @step p a t r h _ ih =>
    cases p with
    | inl s => cases he : first s a with
      | none => simp [thenCode,he] at h
      | some u => cases u with
        | inl j =>
          simp [thenCode,he] at h
          subst t
          obtain ⟨x,hx,hr⟩ := ih
          exact ⟨x,Run.step he hx,hr⟩
        | inr x =>
          simp [thenCode,he] at h
          subst t
          exact ⟨x,Run.halt he,ih⟩
    | inr i => cases he : second i a with
      | none => simp [thenCode,he] at h
      | some u => cases u with
        | inl j =>
          simp [thenCode,he] at h
          subst t
          exact Run.step he ih
        | inr x => simp [thenCode,he] at h

theorem then_run_iff (first : Code S C X) (start : X → I) (second : Code I C R)
    (s : S) (r : R) :
    Run (thenCode first start second) (.inl s) r ↔
      ∃ x, Run first s x ∧ Run second (start x) r := by
  constructor
  · exact then_sound first start second
  · rintro ⟨x,hx,hr⟩
    have lift : ∀ {i}, Run second i r → Run (thenCode first start second) (.inr i) r := by
      intro i h
      induction h with
      | @halt i a r h => exact .halt (a:=a) (by simp [thenCode,h])
      | @step i a j r h _ ih => exact .step (a:=a) (by simp [thenCode,h]) (ih hr)
    induction hx with
    | @halt s a x h => exact .step (a:=a) (by simp [thenCode,h]) (lift hr)
    | @step s a t x h _ ih => exact .step (a:=a) (by simp [thenCode,h]) (ih hr)

def filterCode (code : Code S C X) (filter : X → Option R) : Code S C R := fun s a =>
  match code s a with
  | none => none
  | some (.inl t) => some (.inl t)
  | some (.inr x) => (filter x).map Sum.inr

theorem filter_run_iff (code : Code S C X) (filter : X → Option R) (s : S) (r : R) :
    Run (filterCode code filter) s r ↔ ∃ x, Run code s x ∧ filter x=some r := by
  constructor
  · intro h
    induction h with
    | @halt s a r h =>
      cases e : code s a with
      | none => simp [filterCode,e] at h
      | some u => cases u with
        | inl t => simp [filterCode,e] at h
        | inr x =>
          refine ⟨x,.halt e,?_⟩
          cases hv : filter x <;> simp_all [filterCode]
    | @step s a t r h _ ih =>
      cases e : code s a with
      | none => simp [filterCode,e] at h
      | some u => cases u with
        | inl j =>
          simp [filterCode,e] at h
          subst j
          obtain ⟨x,hx,hf⟩ := ih
          exact ⟨x,.step e hx,hf⟩
        | inr x => cases hf : filter x <;> simp [filterCode,e,hf] at h
  · rintro ⟨x,hx,hf⟩
    induction hx with
    | @halt s a x h => exact .halt (a:=a) (by simp [filterCode,h,hf])
    | @step s a t x h _ ih => exact .step (a:=a) (by simp [filterCode,h]) (ih hf)

end

section
variable {S C R : Type*}

/-- Replay proposed choices, rejecting an exhausted or failed branch. -/
def replay (code : Code S C R) : List C → S → Option R
  | [], _ => none
  | a::as, s =>
    match code s a with
    | none => none
    | some (.inr r) => some r
    | some (.inl t) => replay code as t

theorem run_iff_replay (code : Code S C R) (s : S) (r : R) :
    Run code s r ↔ ∃ as, replay code as s=some r := by
  constructor
  · intro h
    induction h with
    | @halt s a r h => exact ⟨[a],by simp [replay,h]⟩
    | @step s a t r h _ ih =>
      obtain ⟨as,hs⟩ := ih
      exact ⟨a::as,by simpa [replay,h] using hs⟩
  · rintro ⟨as,h⟩
    induction as generalizing s with
    | nil => simp [replay] at h
    | cons a as ih =>
      cases he : code s a with
      | none => simp [replay,he] at h
      | some v => cases v with
        | inl t => exact Run.step he (ih t (by simpa [replay,he] using h))
        | inr x =>
          simp [replay,he] at h
          subst x
          exact Run.halt he

/-- Bounded search for small regression tests only; does not form
part of the indexed machine's resource bounds. -/
def search [BEq S] (code : Code S C Unit) (choices : List C) : ℕ → S → Bool
  | 0, _ => false
  | fuel+1, s => ((choices.filterMap (code s)).eraseDups).any (fun x =>
      match x with
      | .inr () => true
      | .inl t => search code choices fuel t)

end
end P11.Complexity.IndexedMachine
