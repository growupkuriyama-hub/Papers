import P11.CompileChart

namespace P11
namespace GroundTrees

/-- An ordered finite tree. The grammar operations enforce terminal arities. -/
inductive Tree where
  | node (label : Nat) (children : List Tree)


mutual
  def treeEq (t u : Tree) : Decidable (t = u) :=
    match t, u with
    | .node f xs, .node g ys =>
      if h : f = g then
        match forestEq xs ys with
        | isTrue k => isTrue (by rw [h, k])
        | isFalse k => isFalse (fun e => k (Tree.node.inj e).2)
      else isFalse (fun e => h (Tree.node.inj e).1)
  def forestEq (ts us : List Tree) : Decidable (ts = us) :=
    match ts, us with
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | t :: ts, u :: us =>
      match treeEq t u, forestEq ts us with
      | isTrue h, isTrue k => isTrue (by rw [h, k])
      | isFalse h, _ => isFalse (fun e => h (List.cons.inj e).1)
      | _, isFalse k => isFalse (fun e => k (List.cons.inj e).2)
end

instance : DecidableEq Tree := treeEq

inductive Subtree : Tree → Tree → Prop
  | refl (t : Tree) : Subtree t t
  | descend {t y : Tree} {f : Nat} {ys : List Tree} :
    y ∈ ys → Subtree t y → Subtree t (.node f ys)

theorem Subtree.trans {a b c : Tree} (hab : Subtree a b) (hbc : Subtree b c) :
    Subtree a c := by
  induction hbc with
  | refl => exact hab
  | descend hm _ ih => exact .descend hm ih

mutual
  def subtrees : Tree → List Tree
    | .node f ys => .node f ys :: forest ys

  def forest : List Tree → List Tree
    | [] => []
    | t :: ts => subtrees t ++ forest ts
end

theorem mem_forest_of_mem {y : Tree} {ys : List Tree} (hy : y ∈ ys)
    {t : Tree} (ht : t ∈ subtrees y) : t ∈ forest ys := by
  induction ys with
  | nil => simp at hy
  | cons z zs ih =>
    rw [forest, List.mem_append]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl ht
    · exact Or.inr (ih hy)

theorem mem_subtrees {t x : Tree} : t ∈ subtrees x ↔ Subtree t x := by
  constructor
  · exact subtrees_sound x t
  · intro ht
    induction ht with
    | refl => cases t; simp [subtrees]
    | descend hm _ ih =>
      rw [subtrees, List.mem_cons]
      exact Or.inr (mem_forest_of_mem hm ih)
where
  subtrees_sound : ∀ x t, t ∈ subtrees x → Subtree t x
    | .node f ys, t, ht => by
      rw [subtrees, List.mem_cons] at ht
      rcases ht with h | h
      · exact h ▸ .refl t
      · obtain ⟨y, hy, hs⟩ := forest_sound ys t h
        exact .descend hy hs
  forest_sound : ∀ ys t, t ∈ forest ys → ∃ y ∈ ys, Subtree t y
    | [], _, ht => by simp [forest] at ht
    | y :: ys, t, ht => by
      rw [forest, List.mem_append] at ht
      rcases ht with ht | ht
      · exact ⟨y, List.mem_cons_self, subtrees_sound y t ht⟩
      · obtain ⟨z, hz, hc⟩ := forest_sound ys t ht
        exact ⟨z, List.mem_cons_of_mem _ hz, hc⟩

variable {B : Unit → Type} {h : (i : Unit) → Tree → B i}
variable {N : Unit → Type}

def valueCover (G : Grammar h N ()) (x : Tree)
    (inserts : ∀ (a : G.App) j, Subtree (a.args j) (a.rule.op.eval a.args)) :
    G.DownwardCover x where
  values := fun _ => subtrees x
  root := mem_subtrees.mpr (.refl x)
  child := fun a ha j => mem_subtrees.mpr ((inserts a j).trans (mem_subtrees.mp ha))

theorem ranked_operand {m : Nat} (f : Nat) (ts : Fin m → Tree) (j : Fin m) :
    Subtree (ts j) (.node f (List.ofFn ts)) :=
  .descend (List.mem_ofFn.mpr ⟨j, rfl⟩) (.refl (ts j))

theorem accepts_tree [DecidableEq (Grammar.Cell N (fun _ => Tree))]
    {G : Grammar h N ()} (P : G.FinitePresentation) (x : Tree)
    (inserts : ∀ (a : G.App) j, Subtree (a.args j) (a.rule.op.eval a.args)) :
    (P.compile (valueCover G x inserts)).run = true ↔ x ∈ G.lang :=
  P.compile_correct _

end GroundTrees
end P11
