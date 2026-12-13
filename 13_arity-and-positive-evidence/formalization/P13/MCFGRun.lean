import P13.MCFGRule

/-! The local NFA splice and split used in the grammar product.
An actual accepting run can be cut into paths on letters and on
child components, and local paths can be spliced without epsilon
steps. The next layer proves coherence of endpoints across a rule. -/
namespace P13.MCFG

variable {A Q : Type*} {rank : ℕ} {arity : Fin rank → ℕ}

inductive Path (edge : Q → A → Q → Prop) : Q → List A → Q → Prop
  | nil (p : Q) : Path edge p [] p
  | cons {p r q : Q} {a : A} {xs : List A} :
      edge p a r → Path edge r xs q → Path edge p (a::xs) q

theorem Path.append {edge : Q → A → Q → Prop} {p r q : Q} {u v : List A}
    (h : Path edge p u r) (h' : Path edge r v q) : Path edge p (u++v) q := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Path.split {edge : Q → A → Q → Prop} {p q : Q} (u v : List A)
    (h : Path edge p (u++v) q) : ∃ r, Path edge p u r ∧ Path edge r v q := by
  induction u generalizing p with
  | nil => exact ⟨p,.nil p,h⟩
  | cons a u ih =>
    cases h with
    | cons he ht =>
      obtain ⟨r,hu,hv⟩ := ih ht
      exact ⟨r,.cons he hu,hv⟩

theorem Path.single {edge : Q → A → Q → Prop} {p q : Q} {a : A}
    (h : Path edge p [a] q) : edge p a q := by
  cases h with
  | cons he ht => cases ht; exact he

/-- Endpoints are prescribed per whole child component. The local
grammar rule sees a jump from its entry to its exit instead of its
internal path. -/
inductive LocalRun (edge : Q → A → Q → Prop) (jump : Var arity → Q × Q) :
    Q → List (Symbol A arity) → Q → Prop
  | nil (p : Q) : LocalRun edge jump p [] p
  | cons {p r q : Q} {a : A} {ps : List (Symbol A arity)} :
      edge p a r → LocalRun edge jump r ps q → LocalRun edge jump p (Sum.inl a::ps) q
  | child {v : Var arity} {q : Q} {ps : List (Symbol A arity)} :
      LocalRun edge jump (jump v).2 ps q →
        LocalRun edge jump (jump v).1 (Sum.inr v::ps) q

theorem LocalRun.splice {edge : Q → A → Q → Prop} {jump : Var arity → Q × Q}
    (xs : (i : Fin rank) → Tuple A (arity i))
    (runs : ∀ v : Var arity, Path edge (jump v).1 (xs v.1 v.2).val.toList (jump v).2)
    {p q : Q} {ps : List (Symbol A arity)} (h : LocalRun edge jump p ps q) :
    Path edge p (spell xs ps).toList q := by
  induction h with
  | nil p => exact .nil p
  | cons he _ ih => exact .cons he ih
  | child h ih =>
    rename_i v q ps
    exact (runs v).append ih

abbrev Tag (Q : Type*) {rank : ℕ} (arity : Fin rank → ℕ) := Var arity × (Q×Q)

/-- A trace records the actual state pair at each variable occurrence
while splitting a path through one row. The list is in textual order. -/
inductive Trace (edge : Q → A → Q → Prop) (xs : (i : Fin rank) → Tuple A (arity i)) :
    Q → List (Symbol A arity) → Q → List (Tag Q arity) → Prop
  | nil (p : Q) : Trace edge xs p [] p []
  | letter {p r q : Q} {a : A} {ps : List (Symbol A arity)} {tags : List (Tag Q arity)} :
      edge p a r → Trace edge xs r ps q tags → Trace edge xs p (Sum.inl a::ps) q tags
  | child {p r q : Q} {v : Var arity} {ps : List (Symbol A arity)} {tags : List (Tag Q arity)} :
      Path edge p (xs v.1 v.2).val.toList r → Trace edge xs r ps q tags →
        Trace edge xs p (Sum.inr v::ps) q ((v,(p,r))::tags)

theorem trace_exists {edge : Q → A → Q → Prop} (xs : (i : Fin rank) → Tuple A (arity i))
    {p q : Q} (ps : List (Symbol A arity)) (h : Path edge p (spell xs ps).toList q) :
    ∃ tags, Trace edge xs p ps q tags := by
  induction ps generalizing p with
  | nil => cases h; exact ⟨[],.nil _⟩
  | cons a ps ih =>
    rw [spell_cons,FreeMonoid.toList_mul] at h
    obtain ⟨r,ha,hr⟩ := h.split (Symbol.render xs a).toList (spell xs ps).toList
    obtain ⟨tags,ht⟩ := ih hr
    cases a with
    | inl a => exact ⟨tags,.letter ha.single ht⟩
    | inr v => exact ⟨(v,(p,r))::tags,.child ha ht⟩

theorem Trace.keys {edge : Q → A → Q → Prop} {xs : (i : Fin rank) → Tuple A (arity i)}
    {p q : Q} {ps : List (Symbol A arity)} {tags : List (Tag Q arity)}
    (h : Trace edge xs p ps q tags) : tags.map Prod.fst=readVars ps := by
  induction h with
  | nil => rfl
  | letter _ _ ih => exact ih
  | child _ _ ih => simp only [List.map_cons,readVars,ih]

theorem Trace.child_path {edge : Q → A → Q → Prop} {xs : (i : Fin rank) → Tuple A (arity i)}
    {p q : Q} {ps : List (Symbol A arity)} {tags : List (Tag Q arity)}
    (h : Trace edge xs p ps q tags) {t : Tag Q arity} (hm : t∈tags) :
    Path edge t.2.1 (xs t.1.1 t.1.2).val.toList t.2.2 := by
  induction h with
  | nil => simp at hm
  | letter _ _ ih => exact ih hm
  | child he _ ih =>
    rcases List.mem_cons.mp hm with rfl | hh
    · exact he
    · exact ih hh

theorem Trace.toLocal {edge : Q → A → Q → Prop} {xs : (i : Fin rank) → Tuple A (arity i)}
    {p q : Q} {ps : List (Symbol A arity)} {tags : List (Tag Q arity)}
    (h : Trace edge xs p ps q tags) (jump : Var arity → Q × Q)
    (compatible : ∀ t∈tags, jump t.1=t.2) : LocalRun edge jump p ps q := by
  induction h with
  | nil p => exact .nil p
  | letter he _ ih => exact .cons he (ih compatible)
  | @child p r q v ps tags hpath htail ih =>
    have hv : jump v=(p,r) := compatible _ List.mem_cons_self
    have ht := ih (fun t ht => compatible t (List.mem_cons_of_mem _ ht))
    rw [←show (jump v).2=r by rw [hv]] at ht
    have hout := LocalRun.child ht
    rw [show (jump v).1=p by rw [hv]] at hout
    exact hout

end P13.MCFG
