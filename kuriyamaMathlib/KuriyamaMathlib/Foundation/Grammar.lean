import KuriyamaMathlib.Foundation.Evidence
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finite.Prod

namespace KuriyamaMathlib.Foundation

universe u v w n

structure TypedOp {S : Type u} (O : S → Type v) (B : S → Type w)
    (h : (i : S) → O i → B i) where
  arity : Nat
  arg : Fin arity → S
  out : S
  eval : ((j : Fin arity) → O (arg j)) → O out
  evalType : ((j : Fin arity) → B (arg j)) → B out
  preserves : ∀ xs, h out (eval xs) = evalType (fun j => h (arg j) (xs j))

structure Rule {S : Type u} {O : S → Type v} {B : S → Type w}
    (h : (i : S) → O i → B i) (N : S → Type n) where
  op : TypedOp O B h
  lhs : N op.out
  rhs : (j : Fin op.arity) → N (op.arg j)

variable {S : Type u} {O : S → Type v} {B : S → Type w} {obs : S}
variable {h : (i : S) → O i → B i} {N : S → Type n}

structure Grammar (h : (i : S) → O i → B i) (N : S → Type n) (obs : S) where
  rules : Set (Rule h N)
  initial : Set (N obs)

namespace Grammar

inductive Derives (G : Grammar h N obs) : (i : S) → N i → O i → Prop
  | step (r : Rule h N) (hr : r ∈ G.rules)
      (xs : (j : Fin r.op.arity) → O (r.op.arg j))
      (ds : ∀ j, Derives G _ (r.rhs j) (xs j)) :
      Derives G _ r.lhs (r.op.eval xs)

def lang (G : Grammar h N obs) : Set (O obs) :=
  {x | ∃ X ∈ G.initial, Derives G obs X x}

def liftRule (r : Rule h N) (p : (j : Fin r.op.arity) → B (r.op.arg j)) :
    Rule h (fun i => N i × B i) where
  op := r.op
  lhs := (r.lhs, r.op.evalType p)
  rhs := fun j => (r.rhs j, p j)

/-- All lifts of the original rules. Unproductive and unreachable pairs are
    deliberately not pruned; pruning is not needed for closure under filters. -/
def refine (G : Grammar h N obs) (F : Set (B obs)) :
    Grammar h (fun i => N i × B i) obs where
  rules := {q | ∃ r ∈ G.rules, ∃ p, q = liftRule r p}
  initial := {q | q.1 ∈ G.initial ∧ q.2 ∈ F}

theorem derives_lift {G : Grammar h N obs} {F : Set (B obs)}
    {i : S} {X : N i} {x : O i} (d : G.Derives i X x) :
    (G.refine F).Derives i (X, h i x) x := by
  induction d with
  | step r hr xs ds ih =>
    rw [r.op.preserves]
    exact Derives.step (G := G.refine F) (liftRule r (fun j => h (r.op.arg j) (xs j)))
      ⟨r, hr, _, rfl⟩ xs ih

theorem derives_unlift {G : Grammar h N obs} {F : Set (B obs)}
    {i : S} {X : N i × B i} {x : O i} (d : (G.refine F).Derives i X x) :
    G.Derives i X.1 x ∧ h i x = X.2 := by
  induction d with
  | step q hq xs ds ih =>
    obtain ⟨r, hr, p, rfl⟩ := hq
    refine ⟨Derives.step r hr xs (fun j => (ih j).1), ?_⟩
    change h r.op.out (r.op.eval xs) = r.op.evalType p
    rw [r.op.preserves]
    congr 1
    exact funext (fun j => (ih j).2)

theorem refine_lang (G : Grammar h N obs) (F : Set (B obs)) :
    (G.refine F).lang = G.lang ∩ h obs ⁻¹' F := by
  ext x
  constructor
  · rintro ⟨⟨X, p⟩, ⟨hX, hp⟩, hd⟩
    obtain ⟨d, hx⟩ := derives_unlift hd
    exact ⟨⟨X, hX, d⟩, (show h obs x ∈ F from hx.symm ▸ hp)⟩
  · rintro ⟨⟨X, hX, d⟩, hx⟩
    exact ⟨(X, h obs x), ⟨hX, hx⟩, derives_lift d⟩

theorem finite_refine [∀ i, Fintype (B i)] {G : Grammar h N obs}
    (hr : G.rules.Finite) (hi : G.initial.Finite) (F : Set (B obs)) :
    (G.refine F).rules.Finite ∧ (G.refine F).initial.Finite := by
  classical
  constructor
  · have he : (G.refine F).rules =
        ⋃ r ∈ G.rules, Set.range (liftRule r) := by
      ext q
      simp only [refine, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_range]
      exact ⟨fun ⟨r, hr', p, e⟩ => ⟨r, hr', p, e.symm⟩,
        fun ⟨r, hr', p, e⟩ => ⟨r, hr', p, e.symm⟩⟩
    rw [he]
    exact hr.biUnion (fun r _ => Set.finite_range (liftRule r))
  · exact (hi.prod (Set.toFinite F)).subset (by
      intro X hX
      exact hX)

end Grammar

namespace Grammar

def Uses (G : Grammar h N obs) (ops : Set (TypedOp O B h)) : Prop :=
  ∀ r ∈ G.rules, r.op ∈ ops

theorem refine_uses {G : Grammar h N obs} {ops : Set (TypedOp O B h)}
    (hG : G.Uses ops) (F : Set (B obs)) : (G.refine F).Uses ops := by
  intro q hq
  obtain ⟨r, hr, p, rfl⟩ := hq
  exact hG r hr

end Grammar

/-- Finite presentations over one fixed allowed operation set, with no change
    of sort or operation when a fibre filter is applied. -/
def Presented {S : Type u} {O : S → Type v} {B : S → Type w} {obs : S}
    (M : ContextModel S O B obs) (ops : Set (TypedOp O B M.typeOf))
    (L : Set (O obs)) : Prop :=
  ∃ (N : S → Type n) (G : Grammar M.typeOf N obs),
    (∀ i, Finite (N i)) ∧ G.rules.Finite ∧ G.initial.Finite ∧ G.Uses ops ∧
    G.lang = L ∧ M.Substitutable L

section Filter
variable (M : ContextModel S O B obs)
variable (ops : Set (TypedOp O B M.typeOf))
variable [∀ i, Fintype (B i)]
variable {L : Set (O obs)}

theorem filter_presented
    (hL : Presented.{u,v,w,max w n} M ops L) (F : Set (B obs)) :
    Presented.{u,v,w,max w n} M ops (M.fibreFilter L F) := by
  obtain ⟨N, G, hf, hr, hi, hsig, he, hsub⟩ := hL
  letI : ∀ i, Finite (N i) := hf
  obtain ⟨hr', hi'⟩ := G.finite_refine hr hi F
  refine ⟨(fun i => N i × B i), G.refine F, fun i => inferInstance,
    hr', hi', G.refine_uses hsig F, ?_, M.filter_substitutable hsub F⟩
  rw [G.refine_lang, he]
  rfl

variable (F : Set (B obs))

/-- Lemma 3.7 of Paper 11, in the exact finite grammar and context interface.
    The two conclusions quantify over separate characteristic-sample
    operators and TxtEx learners, with scope exactly the presented class. -/
theorem output_fibre_exclusion [Encodable (O obs)]
    (hL : Presented.{u,v,w,max w n} M ops L)
    (hpos : (M.fibreFilter L F).Nonempty) (hneg : (L \ M.fibreFilter L F).Nonempty) :
    Presented.{u,v,w,max w n} M ops (M.fibreFilter L F) ∧
    (∀ {H : Type n} (op : Set (O obs) → H) (language : H → Set (O obs)),
      (∀ L', Presented.{u,v,w,max w n} M ops L' → ∃ K', CharSample op language L' K') →
      ∀ K, CharSample op language L K → (K ∩ (L \ M.fibreFilter L F)).Nonempty) ∧
    (∀ {H : Type n} (learn : List (O obs) → H) (language : H → Set (O obs)),
      (∀ L', Presented.{u,v,w,max w n} M ops L' → TxtExOn learn language L') →
      ∀ s, SemanticLock learn language L s → ∃ x ∈ s, x ∈ L \ M.fibreFilter L F) := by
  have hf := filter_presented M ops hL F
  have hs : M.fibreFilter L F ⊆ L := Set.inter_subset_left
  refine ⟨hf, ?_, ?_⟩
  · intro H op lang hop K hk
    obtain ⟨K', hk'⟩ := hop _ hf
    exact characteristic_exclusion hs hneg hk hk'
  · intro H learn lang hl s hlock
    exact semantic_lock_exclusion hs hneg hpos hlock (hl _ hf)

end Filter
end KuriyamaMathlib.Foundation
