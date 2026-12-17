import P11.CompileChart
import P11.FiniteQuotient

namespace P11
namespace Candidates

universe u v w
variable {S : Type u} {O : S → Type v} {B : S → Type w}
variable {h : (i : S) → O i → B i} {obs : S} {ops : Set (TypedOp O B h)}
variable (C : Candidates ops obs) (D : Set (O obs))

/-- Data from the finite candidate cover. Each entry carries its actual
    operation or value, rather than an assumed enumeration of the output grammar. -/
structure Enumeration where
  sorts : List S
  allSorts : ∀ i, i ∈ sorts
  available : (i : S) → List (C.Available i)
  allAvailable : ∀ i (x : C.Available i), x ∈ available i
  operations : List {f : TypedOp O B h // f ∈ C.funs}
  allOperations : ∀ f : {f : TypedOp O B h // f ∈ C.funs}, f ∈ operations
  contexts : (i : S) → List {c : O i → O obs // c ∈ C.con i}
  allContexts : ∀ i (c : {c : O i → O obs // c ∈ C.con i}), c ∈ contexts i
  subDecision : ∀ i (x : O i), Decidable (x ∈ C.sub i)

namespace Enumeration

variable {C} (E : C.Enumeration)

def optionalRule (f : {f : TypedOp O B h // f ∈ C.funs})
    (xs : (j : Fin f.val.arity) → C.Available (f.val.arg j)) :
    Option {r : Rule h (C.Nonterm D) // r ∈ (C.reconstruct D).rules} :=
  letI := E.subDecision f.val.out (f.val.eval (fun j => (xs j).val))
  if hx : f.val.eval (fun j => (xs j).val) ∈ C.sub f.val.out then
    some ⟨C.rule D f.val xs hx, ⟨f.val, f.property, xs, hx, rfl⟩⟩
  else none

def ruleList : List {r : Rule h (C.Nonterm D) // r ∈ (C.reconstruct D).rules} :=
  E.operations.flatMap fun f =>
    (Grammar.FinitePresentation.tuples (fun j => E.available (f.val.arg j))).filterMap
      (E.optionalRule D f)

theorem ruleList_complete (r : {r : Rule h (C.Nonterm D) // r ∈ (C.reconstruct D).rules}) :
    r ∈ E.ruleList D := by
  obtain ⟨r, f, hf, xs, ho, rfl⟩ := r
  apply List.mem_flatMap.mpr
  refine ⟨⟨f, hf⟩, E.allOperations ⟨f, hf⟩, List.mem_filterMap.mpr ?_⟩
  refine ⟨xs, Grammar.FinitePresentation.mem_tuples _ _ (fun j => E.allAvailable _ _), ?_⟩
  simp [optionalRule, ho]

def optionalStart (mem : ∀ x, Decidable (x ∈ D)) (x : C.Available obs) :
    Option {q : C.Nonterm D obs // q ∈ (C.reconstruct D).initial} :=
  letI := mem x.val
  if hd : x.val ∈ D then some ⟨Quotient.mk _ x, ⟨x, hd, rfl⟩⟩ else none

def startList (mem : ∀ x, Decidable (x ∈ D)) :
    List {q : C.Nonterm D obs // q ∈ (C.reconstruct D).initial} :=
  (E.available obs).filterMap (optionalStart D mem)

theorem startList_complete (mem : ∀ x, Decidable (x ∈ D))
    (q : {q : C.Nonterm D obs // q ∈ (C.reconstruct D).initial}) :
    q ∈ E.startList D mem := by
  obtain ⟨q, x, hx, rfl⟩ := q
  exact List.mem_filterMap.mpr ⟨x, E.allAvailable _ _, by simp [optionalStart, hx]⟩

/-- Compile the actual reconstruction quotient's finite grammar. This list
    enumerates codes with possible duplicates without invoking classical choice. -/
def presentation (mem : ∀ x, Decidable (x ∈ D)) : (C.reconstruct D).FinitePresentation where
  sorts := E.sorts
  allSorts := E.allSorts
  nts := fun i => (E.available i).map (Quotient.mk (C.equiv D i))
  allNts := by
    intro i q
    refine Quotient.inductionOn q (fun x => ?_)
    exact List.mem_map.mpr ⟨x, E.allAvailable _ _, rfl⟩
  rules := E.ruleList D
  allRules := E.ruleList_complete D
  starts := E.startList D mem
  allStarts := E.startList_complete D mem

def shared (mem : ∀ x, Decidable (x ∈ D)) {i : S} (x y : C.Available i) : Bool :=
  (E.contexts i).any fun c => @decide _ (mem (c.val x.val)) && @decide _ (mem (c.val y.val))

theorem shared_spec (mem : ∀ x, Decidable (x ∈ D)) {i : S} (x y : C.Available i) :
    E.shared D mem x y = true ↔ ∃ c ∈ C.con i, c x.val ∈ D ∧ c y.val ∈ D := by
  simp only [shared, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨c, _, hx, hy⟩ => ⟨c.val,c.property,hx,hy⟩,
    fun ⟨c,hc,hx,hy⟩ => ⟨⟨c,hc⟩,E.allContexts i ⟨c,hc⟩,hx,hy⟩⟩

def edgeDecision (mem : ∀ x, Decidable (x ∈ D)) (i : S) [DecidableEq (B i)] :
    DecidableRel (C.edge D (i := i)) := fun x y =>
  decidable_of_iff (h i x.val = h i y.val ∧ E.shared D mem x y = true)
    (and_congr_right (fun _ => shared_spec D E mem x y))

def nontermEq (i : S) [DecidableEq (C.Available i)]
    [DecidableRel (C.edge D (i := i))] : DecidableEq (C.Nonterm D i) :=
  C.decideNonterm D i (E.available i).toFinset
    (fun x => List.mem_toFinset.mpr (E.allAvailable i x))

end Enumeration
end Candidates
end P11

namespace P11
namespace CoverFamily

universe u v w
variable {S : Type u} {O : S → Type v} {B : S → Type w} {obs : S}
variable {h : (i : S) → O i → B i} {ops : Set (TypedOp O B h)}
variable [DecidableEq S] [∀ i, DecidableEq (O i)] [∀ i, DecidableEq (B i)]
variable (F : CoverFamily ops obs)

/-- Only enumerations in the input algebra are supplied. Hypothesis
    nonterminals, rule lists, chart entries and decisions are derived. -/
structure ExecutableCovers where
  sample : (D : Finset (O obs)) → (F.ofSample D).Enumeration
  query : (D : Finset (O obs)) → (x : O obs) →
    (F.Reconstruction D).DownwardCover x

namespace ExecutableCovers
variable {F} (E : F.ExecutableCovers)

private def memSample (D : Finset (O obs)) (x : O obs) :
    Decidable (x ∈ (↑D : Set (O obs))) := inferInstanceAs (Decidable (x ∈ D))

def cellEq (D : Finset (O obs)) : DecidableEq (F.ChartCell D) := by
  letI (i : S) : DecidableEq ((F.ofSample D).Nonterm D i) :=
    letI := (E.sample D).edgeDecision D (memSample D) i
    (E.sample D).nontermEq D i
  exact inferInstance

def charts : F.FiniteCharts where
  eqCell := E.cellEq
  input := fun D x =>
    letI := E.cellEq D
    ((E.sample D).presentation D (memSample D)).compile (E.query D x)
  complete := by
    intro D x hx
    obtain ⟨X, hX, hd⟩ := hx
    letI := E.cellEq D
    exact ⟨X, hX, ((E.sample D).presentation D (memSample D)).covered_of_derives
      (E.query D x) hd (E.query D x).root⟩

/-- Syntactic convergence and the weighted locking bound, using the chart
    compiled from the candidate operands, contexts, operations and query cover. -/
theorem textLearner (fc : F.Complete) {L : Set (O obs)}
    (gen : ∀ x ∈ L, Generated ops obs x) (sub : (termModel ops obs).Substitutable L)
    {K : Finset (O obs)}
    (hk : CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id L K)
    (hne : K.Nonempty) (size : O obs → Nat) :
    TxtExOn E.charts.machine.hyp E.charts.machine.lang L ∧
      ∃ s, SemanticLock E.charts.machine.hyp E.charts.machine.lang L s ∧
        (s.map size).sum ≤ 2 * ∑ x ∈ K, size x :=
  E.charts.textLearner fc gen sub hk hne size

/-- The sharpened locking bound of the current Proposition 3.7. Empty
characteristic samples are impossible for a nonempty target because
reconstruction from the empty sample has no initial classes. -/
theorem textLearner_min_cost (fc : F.Complete) {L : Set (O obs)}
    (gen : ∀ x ∈ L, Generated ops obs x) (sub : (termModel ops obs).Substitutable L)
    {K : Finset (O obs)}
    (hk : CharSample (fun D => ((F.ofSample D).reconstruct D).lang) id L K)
    (hL : L.Nonempty) (size : O obs → Nat) :
    TxtExOn E.charts.machine.hyp E.charts.machine.lang L ∧
      ∃ a ∈ K, (∀ x ∈ K, size a ≤ size x) ∧
        ∃ s, SemanticLock E.charts.machine.hyp E.charts.machine.lang L s ∧
          (s.map size).sum = (∑ x ∈ K, size x) + size a := by
  have hne : K.Nonempty := by
    by_contra hn
    have hK : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst K
    have he : ((F.ofSample (∅ : Set (O obs))).reconstruct ∅).lang = L :=
      hk.2.2 ∅ Set.finite_empty (by simp) (Set.empty_subset L)
    obtain ⟨x, hx⟩ := hL
    rw [← he] at hx
    obtain ⟨_, ⟨_, hx', _⟩, _⟩ := hx
    exact hx'
  refine ⟨(E.textLearner fc gen sub hk hne size).1, ?_⟩
  exact E.charts.machine.locking_min_cost
    (E.charts.machine.char_of_set_operator _ (fun _ => rfl) hk) hne size

end ExecutableCovers
end CoverFamily
end P11
