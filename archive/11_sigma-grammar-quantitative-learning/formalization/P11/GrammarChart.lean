import P11.Saturation
import P11.TextLearner

namespace P11
namespace Grammar

universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w} {obs : S}
variable {h : (i : S) → O i → B i} {N : S → Type n}

abbrev Cell (N : S → Type n) (O : S → Type v) := Sigma fun i => N i × O i

/-- One enumerated rule application with actual typed operand values. -/
structure App (G : Grammar h N obs) where
  rule : Rule h N
  allowed : rule ∈ G.rules
  args : (j : Fin rule.op.arity) → O (rule.op.arg j)

namespace App
variable {G : Grammar h N obs}

def head (a : G.App) : Cell N O :=
  ⟨a.rule.op.out, a.rule.lhs, a.rule.op.eval a.args⟩

def child (a : G.App) (j : Fin a.rule.op.arity) : Cell N O :=
  ⟨a.rule.op.arg j, a.rule.rhs j, a.args j⟩

variable [DecidableEq (Cell N O)]

def clause (a : G.App) : Saturation.Clause (Cell N O) :=
  (a.head, Finset.univ.image a.child)

@[simp] theorem mem_premises (a : G.App) (x : Cell N O) :
    x ∈ a.clause.2 ↔ ∃ j, a.child j = x := by
  simp [clause]
end App

variable (G : Grammar h N obs) [DecidableEq (Cell N O)]

/-- Finite chart data for a query. The supplied cover need only preserve
    a successful derivation of the query; unsuccessful branches are irrelevant.
    Rule and initial-state soundness are either typed witnesses or fields
    verified by the finite-cover implementation. -/
structure ChartInput (x : O obs) where
  pool : Finset (Cell N O)
  apps : List G.App
  finals : Finset (Cell N O)
  bounded : ∀ a ∈ apps, a.head ∈ pool
  final_spec : ∀ c ∈ finals, ∃ X ∈ G.initial, c = ⟨obs, X, x⟩
  final_complete : ∀ X ∈ G.initial, (⟨obs, X, x⟩ : Cell N O) ∈ pool →
    (⟨obs, X, x⟩ : Cell N O) ∈ finals
  app_complete : ∀ a : G.App, a.head ∈ pool → (∀ j, a.child j ∈ pool) → a ∈ apps

/-- A derivation whose cells all belong to a supplied finite cover. -/
inductive Covered (U : Finset (Cell N O)) : Cell N O → Prop
  | step (a : G.App) : a.head ∈ U → (∀ j, Covered U (a.child j)) → Covered U a.head

namespace ChartInput
variable {G} {x : O obs} (Q : G.ChartInput x)

def clauses : Finset (Saturation.Clause (Cell N O)) :=
  (Q.apps.map App.clause).toFinset

theorem mem_clauses {r : Saturation.Clause (Cell N O)} :
    r ∈ Q.clauses ↔ ∃ a ∈ Q.apps, a.clause = r := by
  simp [clauses]

theorem clauses_bounded : ∀ r ∈ Q.clauses, r.1 ∈ Q.pool := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := Q.mem_clauses.mp hr
  exact Q.bounded a ha

theorem chart_derives {c : Cell N O} (hc : Saturation.Derivable Q.clauses c) :
    G.Derives c.1 c.2.1 c.2.2 := by
  induction hc with
  | rule r hr _ ih =>
    obtain ⟨a, _, rfl⟩ := Q.mem_clauses.mp hr
    exact Derives.step a.rule a.allowed a.args (fun j =>
      ih (a.child j) ((a.mem_premises _).mpr ⟨j, rfl⟩))

omit [DecidableEq (Cell N O)] in
theorem covered_mem {c : Cell N O} (hc : G.Covered Q.pool c) : c ∈ Q.pool := by
  cases hc with | step _ ha _ => exact ha

theorem chart_complete {c : Cell N O} (hc : G.Covered Q.pool c) :
    Saturation.Derivable Q.clauses c := by
  induction hc with
  | step a ha hd ih =>
    apply Saturation.Derivable.rule a.clause
      (Q.mem_clauses.mpr ⟨a, Q.app_complete a ha (fun j => Q.covered_mem (hd j)), rfl⟩)
    intro c hc
    obtain ⟨j, rfl⟩ := (a.mem_premises c).mp hc
    exact ih j

def run : Bool := Saturation.accepts Q.clauses Q.pool Q.finals

theorem run_correct (hc : x ∈ G.lang →
    ∃ X ∈ G.initial, G.Covered Q.pool (⟨obs, X, x⟩ : Cell N O)) :
    Q.run = true ↔ x ∈ G.lang := by
  rw [run, Saturation.accepts_spec _ _ _ Q.clauses_bounded]
  constructor
  · rintro ⟨c, hf, hd⟩
    obtain ⟨X, hi, rfl⟩ := Q.final_spec c hf
    exact ⟨X, hi, Q.chart_derives hd⟩
  · intro hx
    obtain ⟨X, hi, hd⟩ := hc hx
    exact ⟨_, Q.final_complete X hi (Q.covered_mem hd), Q.chart_complete hd⟩

end ChartInput
end Grammar
end P11

namespace P11
namespace CoverFamily

universe u v w
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S}
variable {ops : Set (TypedOp O B h)}

variable (F : CoverFamily ops obs) [DecidableEq (O obs)]

abbrev Reconstruction (D : Finset (O obs)) := (F.ofSample D).reconstruct D
abbrev ChartCell (D : Finset (O obs)) :=
  Grammar.Cell ((F.ofSample D).Nonterm D) O

/-- Executable presentation of the finite candidate covers. The quotient
    cell equality and the covered rule applications are supplied uniformly;
    neither a membership oracle nor a language equality test is a field. -/
structure FiniteCharts where
  eqCell : ∀ D : Finset (O obs), DecidableEq (F.ChartCell D)
  input : ∀ (D : Finset (O obs)) (x : O obs), @Grammar.ChartInput S O B obs h ((F.ofSample D).Nonterm D)
    (F.Reconstruction D) x
  complete : ∀ (D : Finset (O obs)) (x : O obs), x ∈ (F.Reconstruction D).lang →
    ∃ X ∈ (F.Reconstruction D).initial,
      (F.Reconstruction D).Covered (input D x).pool (⟨obs, X, x⟩ : F.ChartCell D)

namespace FiniteCharts
variable {F} (C : F.FiniteCharts)

def accepts (D : Finset (O obs)) (x : O obs) : Bool :=
  letI := C.eqCell D
  (C.input D x).run

omit [DecidableEq (O obs)] in
theorem accepts_sound_complete (D : Finset (O obs)) (x : O obs) :
    C.accepts D x = true ↔ x ∈ (F.Reconstruction D).lang := by
  letI := C.eqCell D
  exact (C.input D x).run_correct (C.complete D x)

def machine : TextLearner.Machine (O obs) :=
  ⟨fun D => (F.Reconstruction D).lang, C.accepts, C.accepts_sound_complete⟩

theorem textLearner (fc : F.Complete) {L : Set (O obs)}
    (gen : ∀ x ∈ L, Generated ops obs x) (sub : (termModel ops obs).Substitutable L)
    {K : Finset (O obs)}
    (hk : CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id L K)
    (hne : K.Nonempty) (size : O obs → Nat) :
    TxtExOn C.machine.hyp C.machine.lang L ∧
      ∃ s, SemanticLock C.machine.hyp C.machine.lang L s ∧
        (s.map size).sum ≤ 2 * ∑ x ∈ K, size x :=
  F.textLearner_of_membership fc C.accepts C.accepts_sound_complete gen sub K hk hne size

end FiniteCharts
end CoverFamily
end P11
