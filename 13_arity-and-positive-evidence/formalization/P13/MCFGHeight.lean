import P13.MCFGReplace

/-! Lemma 4.2: a shortest accepted parse, with a minimal-node tie
break for its actual yield, has no repeated annotated label on a
path. A zero-weight change must preserve the yield itself. -/
namespace P13.MCFG

universe u v w
variable {A : Type u} {N : Type v} {Q : Type w}

def Grammar.Good (G : Grammar A N) : Prop :=
  ∀ X r, r∈G.rules X → r.template.Ordered ∧ r.template.NonAdjacent

namespace ATree

variable {G : Grammar A N} {edge : Q → A → Q → Prop}

inductive Route :
    {ℓ : Label G Q} → ATree G edge ℓ → List (Label G Q) → Prop
  | single {ℓ : Label G Q} (t : ATree G edge ℓ) : Route t [ℓ]
  | down {X : N} {outer : Fin (G.fan X) → Q×Q}
      {r : Shape A N G.fan X} {hr : r∈G.rules X}
      {jump : Var (fun i => G.fan (r.child i)) → Q×Q}
      {rows : ∀ j, LocalRun edge jump (outer j).1 (r.template.body j) (outer j).2}
      {kids : (i : Fin r.rank) → ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩}
      {ls : List (Label G Q)} (i : Fin r.rank) :
      Route (kids i) ls → Route (ATree.node r hr jump rows kids) (⟨X,outer⟩::ls)

private theorem tuple_heq {d e : ℕ} {x : Tuple A d} {y : Tuple A e}
    (h : d=e) (he : ∀ i, x i=y (Fin.cast h i)) : HEq x y := by
  cases h
  exact heq_of_eq (funext he)

theorem node_child_comparison {X : N} {outer : Fin (G.fan X) → Q×Q}
    (r : Shape A N G.fan X) (hr : r∈G.rules X)
    (jump : Var (fun i => G.fan (r.child i)) → Q×Q)
    (rows : ∀ j, LocalRun edge jump (outer j).1 (r.template.body j) (outer j).2)
    (kids : (i : Fin r.rank) → ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩)
    (i : Fin r.rank) (good : G.Good) :
    let t := ATree.node r hr jump rows kids
    (kids i).weight ≤ t.weight ∧ (kids i).nodes < t.nodes ∧
      ((kids i).weight=t.weight → HEq (kids i).eval t.eval) := by
  refine ⟨Tree.child_weight_le r hr (fun j => (kids j).forget) i,
    Tree.child_nodes_lt r hr (fun j => (kids j).forget) i,?_⟩
  intro h
  obtain ⟨hf,hs⟩ := Tree.equal_child_preserves_tuple r hr (fun i => (kids i).forget) i
    (good X r hr).1 (good X r hr).2 h
  exact (tuple_heq hf hs).symm

/-- Members of a route's label list locate actual subtrees with
that full annotation. An equal-weight descendant has the same
tuple, even when intermediate types are dependent. -/
theorem Route.find_subtree {ℓ : Label G Q} {t : ATree G edge ℓ}
    {ls : List (Label G Q)} (hp : Route t ls) (good : G.Good)
    {m : Label G Q} (hm : m∈ls) :
    ∃ b : ATree G edge m, b.weight≤t.weight ∧ b.nodes≤t.nodes ∧
      (b.weight=t.weight → HEq b.eval t.eval) := by
  induction hp with
  | single t =>
    have hE := List.mem_singleton.mp hm
    subst m
    exact ⟨t,Nat.le_refl _,Nat.le_refl _,fun _ => HEq.rfl⟩
  | @down X outer r hr jump rows kids ls i sub ih =>
    rcases List.mem_cons.mp hm with hm | hm
    · subst m
      exact ⟨ATree.node r hr jump rows kids,Nat.le_refl _,Nat.le_refl _,fun _ => HEq.rfl⟩
    · obtain ⟨b,hW,hN,hE⟩ := ih hm
      obtain ⟨hc,hn,he⟩ := node_child_comparison r hr jump rows kids i good
      refine ⟨b,hW.trans hc,hN.trans hn.le,?_⟩
      intro h
      have ha : b.weight = (kids i).weight := by omega
      have hb : (kids i).weight = (ATree.node r hr jump rows kids).weight := by omega
      exact (hE ha).trans (he hb)

def Improves {ℓ : Label G Q} (b t : ATree G edge ℓ) : Prop :=
  b.weight<t.weight ∨ (b.eval=t.eval ∧ b.nodes<t.nodes)

theorem Route.repeated_improves {ℓ : Label G Q} {t : ATree G edge ℓ}
    {ls : List (Label G Q)} (h : Route t ls) (good : G.Good)
    (bad : ¬ls.Nodup) : ∃ b, Improves b t := by
  classical
  induction h with
  | single t => exact (bad (List.nodup_singleton _)).elim
  | @down X outer r hr jump rows kids ls i sub ih =>
    by_cases hm : (⟨X,outer⟩ : Label G Q)∈ls
    · obtain ⟨b,hW,hN,hE⟩ := sub.find_subtree good hm
      obtain ⟨hc,hn,he⟩ := node_child_comparison r hr jump rows kids i good
      have hle := hW.trans hc
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact ⟨b,.inl hlt⟩
      · have ha : b.weight = (kids i).weight := by omega
        have hb : (kids i).weight = (ATree.node r hr jump rows kids).weight := by omega
        exact ⟨b,.inr ⟨eq_of_heq ((hE ha).trans (he hb)),hN.trans_lt hn⟩⟩
    · have hDup : ¬ls.Nodup := fun ht => bad (List.nodup_cons.mpr ⟨hm,ht⟩)
      obtain ⟨b,hb⟩ := ih hDup
      refine ⟨replace r hr jump rows kids i b,?_⟩
      rcases hb with hWeight | ⟨hEval,hNodes⟩
      · exact .inl (replace_weight_lt r hr jump rows kids i b hWeight)
      · exact .inr ⟨replace_eval_eq r hr jump rows kids i b hEval,
          replace_nodes_lt r hr jump rows kids i b hNodes⟩

/-- Changing the annotated root label is not needed to contradict
global shortest/minimal-node choice. Thus it is enough to minimize
on the class with this fixed root annotation. -/
def Minimal {ℓ : Label G Q} (t : ATree G edge ℓ) : Prop :=
  (∀ b : ATree G edge ℓ, t.weight≤b.weight) ∧
    ∀ b : ATree G edge ℓ, b.eval=t.eval → t.nodes≤b.nodes

theorem Route.nodup_of_minimal {ℓ : Label G Q} {t : ATree G edge ℓ}
    {ls : List (Label G Q)} (h : Route t ls) (good : G.Good) (hm : Minimal t) : ls.Nodup := by
  by_contra hDup
  obtain ⟨b,hb⟩ := h.repeated_improves good hDup
  rcases hb with hW | ⟨he,hN⟩
  · exact (not_lt_of_ge (hm.1 b)) hW
  · exact (not_lt_of_ge (hm.2 b he)) hN

theorem Route.length_le_annotation_bound [Fintype N] [Fintype Q]
    {ℓ : Label G Q} {t : ATree G edge ℓ} {ls : List (Label G Q)}
    (h : Route t ls) (good : G.Good) (hm : Minimal t) (f : ℕ) (hf : ∀ X, G.fan X≤f) :
    ls.length ≤ Fintype.card N * (Fintype.card Q)^(2*f) := by
  classical
  have hn := h.nodup_of_minimal good hm
  calc
    _ = ls.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ Fintype.card (Label G Q) := Finset.card_le_univ _
    _ ≤ _ := annotation_card G f hf

/-- Bridge from an ordinary parse and an actual accepting run to
the concrete annotated height bound. There is no change of parse
when choosing the annotation. -/
theorem exists_annotated_height_bound [Fintype N] [Fintype Q]
    {X : N} (t : Tree G X) (outer : Fin (G.fan X) → Q×Q)
    (good : G.Good) (f : ℕ) (hf : ∀ Y, G.fan Y≤f)
    (hRun : ∀ j, Path edge (outer j).1 (t.eval j).val.toList (outer j).2)
    (hMin : ∀ b : Tree G X,
      (∀ j, Path edge (outer j).1 (b.eval j).val.toList (outer j).2) →
      t.weight≤b.weight)
    (hTie : ∀ b : Tree G X, b.eval=t.eval → t.nodes≤b.nodes) :
    ∃ a : ATree G edge ⟨X,outer⟩, a.forget=t ∧
      ∀ ls, Route a ls → ls.length≤Fintype.card N*(Fintype.card Q)^(2*f) := by
  obtain ⟨a,ha⟩ := exists_of_runs t outer hRun
  have hm : Minimal a := by
    constructor
    · intro b
      change a.forget.weight ≤ b.forget.weight
      rw [ha]
      exact hMin b.forget b.runs
    · intro b hb
      change b.forget.eval=a.forget.eval at hb
      rw [ha] at hb
      change a.forget.nodes≤b.forget.nodes
      rw [ha]
      exact hTie b.forget hb
  exact ⟨a,ha,fun _ h => h.length_le_annotation_bound good hm f hf⟩

end ATree
end P13.MCFG
