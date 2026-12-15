import P13.RegularTestScanWork
import P13.DiagnosticSupport.AdjacencyDFS

/-! Exact finite reachability marks for the regular-test criterion. This
does not use mergeability in the unfiltered transition graph. -/
namespace P13.RegularTestGraph

open Relation
open P11.GraphDFS
variable {Q A : Type} (step : Q → A → Q)

def labelledArc {V : Type} (d : V → A → V) (p q : V) : Prop :=
  ∃ a, d p a = q

theorem path_iff_reaches {V : Type} (d : V → A → V) (p q : V) :
    ReflTransGen (labelledArc d) p q ↔ reaches d p q := by
  constructor
  · intro h
    induction h with
    | refl => exact reaches_refl d _
    | tail _ he ih =>
      obtain ⟨a,rfl⟩ := he
      exact reaches_trans d ih ⟨[a], rfl⟩
  · rintro ⟨w,hw⟩
    subst q
    induction w generalizing p with
    | nil => exact ReflTransGen.refl
    | cons a w ih => exact ReflTransGen.head ⟨a,rfl⟩ (ih (d p a))

def restrictedArc (r s : Q × Q) : Prop :=
  labelledArc (pairStep step) r s ∧ sameSCC step r.2 s.2

theorem restricted_path_iff (r s : Q × Q) :
    ReflTransGen (restrictedArc step) r s ↔
      ∃ w, stays step r.2 w ∧ run (pairStep step) r w = s := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨[], trivial, rfl⟩
    | @head x y he _ ih =>
      obtain ⟨⟨a, rfl⟩, hc⟩ := he
      obtain ⟨w, hw, he⟩ := ih
      exact ⟨a :: w, ⟨hc, hw⟩, he⟩
  · rintro ⟨w,hw,h⟩
    subst s
    induction w generalizing r with
    | nil => exact ReflTransGen.refl
    | cons a w ih => exact ReflTransGen.head ⟨⟨a, rfl⟩, hw.1⟩ (ih _ hw.2)

theorem restricted_to_diagonal_iff (r : Q × Q) :
    (∃ q, ReflTransGen (restrictedArc step) r (q,q)) ↔
      ∃ w, stays step r.2 w ∧ run step r.1 w = run step r.2 w := by
  obtain ⟨p,q⟩ := r
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨w,hw,he⟩ := (restricted_path_iff step _ _).1 h
    rw [pair_run, Prod.mk.injEq] at he
    exact ⟨w, hw, he.1.trans he.2.symm⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨run step q w, (restricted_path_iff step _ _).2
      ⟨w, hw, by simp [he]⟩⟩

section
variable {V : Type} [DecidableEq V]

/-- A single reverse search from a seed list marks exactly the forward
preimage of that list under reflexive transitive closure. -/
theorem reverse_search_exact {rev : V → List V} {R : V → V → Prop}
    (hrev : ∀ x y, Arc rev x y ↔ R y x)
    {seed : List V} {t : Finset V} {trace : List V} {k : Nat}
    (h : Run rev ∅ seed t trace k) (x : V) :
    x ∈ t ↔ ∃ y ∈ seed, ReflTransGen R x y := by
  rw [h.reachable]
  constructor
  · rintro ⟨y, hy, hpath⟩
    exact ⟨y, hy, (hpath.mono fun x y e => (hrev x y).1 e).swap⟩
  · rintro ⟨y, hy, hpath⟩
    exact ⟨y, hy, hpath.swap.mono fun y x e => (hrev y x).2 e⟩
end

section
variable [DecidableEq Q]

def marks (fromStart : Finset Q) (separation reset : Finset (Q × Q))
    (r : Q × Q) : Bool :=
  decide (r.1 ∈ fromStart ∧ r ∈ separation ∧ r ∈ reset)

/-- The three DFS runs implementing the three marks. The seed hypotheses
specify the ordered accepting/rejecting pairs and all diagonal pairs. -/
theorem marks_exact (accept : Q → Bool) (i : Q)
    (dfa : Q → List Q) (reverseSquare reverseRestricted : Q × Q → List (Q × Q))
    (hdfa : ∀ x y, Arc dfa x y ↔ labelledArc step x y)
    (hsquare : ∀ x y, Arc reverseSquare y x ↔ labelledArc (pairStep step) x y)
    (hfiltered : ∀ x y, Arc reverseRestricted y x ↔ restrictedArc step x y)
    (sepSeeds resetSeeds : List (Q × Q))
    (hsep : ∀ r, r ∈ sepSeeds ↔ accept r.1 = true ∧ accept r.2 = false)
    (hreset : ∀ r, r ∈ resetSeeds ↔ ∃ q, r = (q,q))
    {T : Finset Q} {M N : Finset (Q × Q)}
    {trace₁ : List Q} {trace₂ trace₃ : List (Q × Q)} {k₁ k₂ k₃ : Nat}
    (h₁ : Run dfa ∅ [i] T trace₁ k₁)
    (h₂ : Run reverseSquare ∅ sepSeeds M trace₂ k₂)
    (h₃ : Run reverseRestricted ∅ resetSeeds N trace₃ k₃)
    (r : Q × Q) :
    marks T M N r = true ↔ admissible step accept i r := by
  have hStart : r.1 ∈ T ↔ reaches step i r.1 := by
    rw [h₁.reachable]
    simp only [List.mem_singleton, exists_eq_left]
    rw [← path_iff_reaches step]
    exact ⟨fun h => h.mono (fun x y e => (hdfa x y).1 e),
      fun h => h.mono (fun x y e => (hdfa x y).2 e)⟩
  have hSep : r ∈ M ↔ separates step accept r.1 r.2 := by
    rw [reverse_search_exact (fun y x => hsquare x y) h₂]
    obtain ⟨p,q⟩ := r
    rw [separates_iff_square_targets]
    simp only [hsep, path_iff_reaches]
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨s, h, hs⟩
    · rintro ⟨s, h, hs⟩
      exact ⟨s, hs, h⟩
  have hReset : r ∈ N ↔ ∃ w, stays step r.2 w ∧ run step r.1 w = run step r.2 w := by
    rw [reverse_search_exact (fun y x => hfiltered x y) h₃, ← restricted_to_diagonal_iff]
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨q, rfl⟩ := (hreset s).1 hs
      exact ⟨q, h⟩
    · rintro ⟨q, h⟩
      exact ⟨(q,q), (hreset _).2 ⟨q,rfl⟩, h⟩
  simp [marks, admissible, hStart, hSep, hReset]
end

end P13.RegularTestGraph
