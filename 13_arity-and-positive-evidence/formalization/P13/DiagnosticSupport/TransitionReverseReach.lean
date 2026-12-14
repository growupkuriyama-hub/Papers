import P13.DiagnosticSupport.AdjacencyDFS
import P13.DiagnosticSupport.TransitionBoundedBranch
import Mathlib.Tactic.Ring

/-! Reverse search from all diagonal pairs, with complete path semantics
and a linear bound on mark/adjacency work. -/
namespace P11.FixedTyping.LabelledGraph

open Relation
variable {V Q A : Type*}

def HasArc (d : V → A → V) (p q : V) : Prop := ∃ a, d p a = q

theorem reach_iff_arcPath (d : V → A → V) (p q : V) :
    Reach d p q ↔ ReflTransGen (HasArc d) p q := by
  constructor
  · rintro ⟨w,hw⟩
    subst q
    induction w generalizing p with
    | nil => exact ReflTransGen.refl
    | cons a w ih => exact ReflTransGen.head ⟨a,rfl⟩ (ih (d p a))
  · intro hp
    induction hp with
    | refl => exact ⟨[],rfl⟩
    | tail _ he ih =>
      obtain ⟨a,rfl⟩ := he
      exact ih.trans ⟨[a],rfl⟩

theorem reverseMark_spec [DecidableEq Q]
    (d : Q → A → Q) (rev : Q × Q → List (Q × Q))
    (hrev : ∀ x y, GraphDFS.Arc rev x y ↔ HasArc (pairStep d) y x)
    (D : List (Q × Q)) (hD : ∀ p, p ∈ D ↔ ∃ z : Q, p = (z,z))
    {T : Finset (Q × Q)} {trace : List (Q × Q)} {k : ℕ}
    (h : GraphDFS.Run rev ∅ D T trace k) (p : Q × Q) :
    Mergeable d p ↔ p.1 ≠ p.2 ∧ p ∈ T := by
  rw [h.reachable]
  constructor
  · rintro ⟨hne,z,hz⟩
    exact ⟨hne,(z,z),(hD _).mpr ⟨z,rfl⟩,
      ((reach_iff_arcPath _ _ _).mp hz).swap.mono (fun x y he => (hrev x y).mpr he)⟩
  · rintro ⟨hne,x,hx,hr⟩
    obtain ⟨z,rfl⟩ := (hD _).mp hx
    exact ⟨hne,z,(reach_iff_arcPath _ _ _).mpr
      (hr.mono (fun x y he => (hrev x y).mp he)).swap⟩

theorem reverseMark_cost [Fintype Q] [DecidableEq Q]
    {rev : Q × Q → List (Q × Q)} {D : List (Q × Q)}
    {T : Finset (Q × Q)} {trace : List (Q × Q)} {k : ℕ}
    (h : GraphDFS.Run rev ∅ D T trace k) (a : ℕ)
    (hD : D.length ≤ Fintype.card Q)
    (hrows : (∑ p : Q × Q, (rev p).length) ≤ Fintype.card Q^2*a) :
    k ≤ 1+2*Fintype.card Q+(2*a+4)*Fintype.card Q^2 := by
  have hh := h.cost_bound
  rw [Fintype.card_prod,← pow_two] at hh
  calc
    _ ≤ 1+2*Fintype.card Q+2*(Fintype.card Q^2*a)+4*Fintype.card Q^2 := by omega
    _ = _ := by ring

end P11.FixedTyping.LabelledGraph
