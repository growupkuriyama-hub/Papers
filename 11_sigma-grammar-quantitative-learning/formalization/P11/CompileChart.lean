import P11.GrammarChart
import Mathlib.Data.List.Pi

namespace P11
namespace Grammar

universe u v w n
variable {S : Type u} {O : S → Type v} {B : S → Type w} {obs : S}
variable {h : (i : S) → O i → B i} {N : S → Type n}
variable (G : Grammar h N obs)

/-- Finite enumerations of the grammar itself, independent of the queried object. -/
structure FinitePresentation where
  sorts : List S
  allSorts : ∀ i, i ∈ sorts
  nts : (i : S) → List (N i)
  allNts : ∀ i (X : N i), X ∈ nts i
  rules : List {r : Rule h N // r ∈ G.rules}
  allRules : ∀ r : {r : Rule h N // r ∈ G.rules}, r ∈ rules
  starts : List {X : N obs // X ∈ G.initial}
  allStarts : ∀ X : {X : N obs // X ∈ G.initial}, X ∈ starts

/-- A finite value cover is closed downwards under every matching rule
    application. This is a property of the operations, not a membership test. -/
structure DownwardCover (x : O obs) where
  values : (i : S) → List (O i)
  root : x ∈ values obs
  child : ∀ (a : G.App), a.rule.op.eval a.args ∈ values a.rule.op.out →
    ∀ j, a.args j ∈ values (a.rule.op.arg j)

namespace FinitePresentation

variable {G} (P : G.FinitePresentation)
variable [DecidableEq (Cell N O)] {x : O obs} (V : G.DownwardCover x)

def pool : Finset (Cell N O) :=
  (P.sorts.flatMap fun i => (P.nts i).flatMap fun X =>
      (V.values i).map fun y => (⟨i, X, y⟩ : Cell N O)).toFinset

theorem mem_pool (c : Cell N O) : c ∈ P.pool V ↔ c.2.2 ∈ V.values c.1 := by
  constructor
  · intro hc
    simp only [pool, List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hc
    obtain ⟨i, _, X, _, y, hy, rfl⟩ := hc
    exact hy
  · rcases c with ⟨i, X, y⟩
    intro hy
    simp only [pool, List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_toList]
    exact ⟨i, P.allSorts i, X, P.allNts i X, y, hy, rfl⟩

def tuples {m : Nat} {K : Fin m → Type v} (cs : ∀ j, List (K j)) :
    List (∀ j, K j) :=
  (List.pi (List.finRange m) cs).map fun f j => f j (List.mem_finRange j)

theorem mem_tuples {m : Nat} {K : Fin m → Type v} (cs : ∀ j, List (K j))
    (f : ∀ j, K j) (hf : ∀ j, f j ∈ cs j) : f ∈ tuples cs := by
  apply List.mem_map.mpr
  exact ⟨fun j _ => f j, (List.mem_pi cs _).mpr (fun j _ => hf j), rfl⟩

private theorem length_listPi {I : Type} [DecidableEq I] {K : I → Type v}
    (ls : List I) (cs : ∀ j, List (K j)) :
    (List.pi ls cs).length = (ls.map fun j => (cs j).length).prod := by
  induction ls with
  | nil => simp
  | cons i ls ih =>
    simp [List.length_flatMap, List.map_const', ih]

/-- Bound pre-filter tuple enumeration, including the one empty tuple
    for a nullary operation. This is a count, not a time-complexity claim. -/
theorem tuples_count_le {m : Nat} {K : Fin m → Type v} (cs : ∀ j, List (K j))
    (q : Nat) (hq : ∀ j, (cs j).length ≤ q) : (tuples cs).length ≤ q ^ m := by
  have bound (ls : List (Fin m)) : (ls.map fun j => (cs j).length).prod ≤ q ^ ls.length := by
    induction ls with
    | nil => simp
    | cons i ls ih =>
      simpa [pow_succ', List.prod_cons] using Nat.mul_le_mul (hq i) ih
  simpa [tuples, length_listPi] using bound (List.finRange m)

def apps : List G.App :=
  (P.rules.flatMap fun r =>
    (tuples (fun j => V.values (r.val.op.arg j))).map
      fun ys => (⟨r.val, r.property, ys⟩ : G.App)).filter
        (fun a => decide (a.head ∈ P.pool V))

theorem apps_bounded (a : G.App) (ha : a ∈ P.apps V) : a.head ∈ P.pool V := by
  simp only [apps, List.mem_filter, decide_eq_true_eq] at ha
  exact ha.2

theorem apps_complete (a : G.App) (hh : a.head ∈ P.pool V)
    (hc : ∀ j, a.child j ∈ P.pool V) : a ∈ P.apps V := by
  rcases a with ⟨r, hr, ys⟩
  simp only [apps, List.mem_filter, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    decide_eq_true_eq]
  exact ⟨⟨⟨r, hr⟩, P.allRules ⟨r, hr⟩, ys,
    mem_tuples _ _ (fun j => (P.mem_pool V _).mp (hc j)), rfl⟩, hh⟩

def finals : Finset (Cell N O) :=
  (P.starts.map fun X => (⟨obs, X.val, x⟩ : Cell N O)).toFinset

def compile : G.ChartInput x where
  pool := P.pool V
  apps := P.apps V
  finals := P.finals (x := x)
  bounded := P.apps_bounded V
  final_spec := by
    intro c hc
    simp only [finals, List.mem_toFinset, List.mem_map] at hc
    obtain ⟨X, _, rfl⟩ := hc
    exact ⟨X.val, X.property, rfl⟩
  final_complete := by
    intro X hx _
    simp only [finals, List.mem_toFinset, List.mem_map]
    exact ⟨⟨X, hx⟩, P.allStarts ⟨X, hx⟩, rfl⟩
  app_complete := P.apps_complete V

theorem covered_of_derives {i : S} {X : N i} {y : O i} (hd : G.Derives i X y)
    (hy : y ∈ V.values i) :
    G.Covered (P.pool V) ⟨i, X, y⟩ := by
  induction hd with
  | step r hr ys _ ih =>
    let a : G.App := ⟨r, hr, ys⟩
    exact Covered.step a ((P.mem_pool V a.head).mpr hy) (fun j => ih j (V.child a hy j))

theorem compile_correct : (P.compile V).run = true ↔ x ∈ G.lang := by
  apply (P.compile V).run_correct
  rintro ⟨X, hX, hd⟩
  exact ⟨X, hX, P.covered_of_derives V hd V.root⟩

end FinitePresentation
end Grammar
end P11
