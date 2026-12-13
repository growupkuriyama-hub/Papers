import P13.MCFGContractionWeight

/-! The concrete annotated trees used for a shortest-parse argument.
Unlike the propositional annotation predicate, these retain the joint
state label at every node so that ancestor positions can be compared. -/
namespace P13.MCFG

universe u v w
variable {A : Type u} {N : Type v} {Q : Type w}

inductive ATree (G : Grammar A N) (edge : Q → A → Q → Prop) :
    Label G Q → Type (max (max u v) w)
  | node {X : N} {outer : Fin (G.fan X) → Q×Q}
      (r : Shape A N G.fan X) (legal : r∈G.rules X)
      (jump : Var (fun i => G.fan (r.child i)) → Q×Q)
      (rows : ∀ j, LocalRun edge jump (outer j).1 (r.template.body j) (outer j).2)
      (kids : (i : Fin r.rank) → ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩) :
      ATree G edge ⟨X,outer⟩

namespace ATree

variable {G : Grammar A N} {edge : Q → A → Q → Prop} {ℓ : Label G Q}

def forget : {l : Label G Q} → ATree G edge l → Tree G l.1
  | _, .node r hr _ _ kids => .node r hr fun i => (kids i).forget

def eval (t : ATree G edge ℓ) : Tuple A (G.fan ℓ.1) := t.forget.eval

def weight (t : ATree G edge ℓ) : ℕ := t.forget.weight

def nodes (t : ATree G edge ℓ) : ℕ := t.forget.nodes

theorem forget_annotated (t : ATree G edge ℓ) : t.forget.annotated edge ℓ.2 := by
  induction t with
  | node r hr jump rows kids ih => exact ⟨jump,rows,ih⟩

theorem runs (t : ATree G edge ℓ) :
    ∀ j, Path edge (ℓ.2 j).1 (t.eval j).val.toList (ℓ.2 j).2 :=
  (Tree.annotated_iff_runs edge t.forget ℓ.2).mp t.forget_annotated

theorem exists_of_annotation {X : N} (t : Tree G X) (outer : Fin (G.fan X) → Q×Q)
    (h : t.annotated edge outer) :
    ∃ a : ATree G edge ⟨X,outer⟩, a.forget=t := by
  induction t with
  | node r hr children ih =>
    obtain ⟨jump,rows,ha⟩ := h
    have he (i : Fin r.rank) := ih i (fun j => jump ⟨i,j⟩) (ha i)
    choose kids hkids using he
    exact ⟨.node r hr jump rows kids,congrArg (Tree.node r hr) (funext hkids)⟩

theorem exists_of_runs {X : N} (t : Tree G X) (outer : Fin (G.fan X) → Q×Q)
    (h : ∀ j, Path edge (outer j).1 (t.eval j).val.toList (outer j).2) :
    ∃ a : ATree G edge ⟨X,outer⟩, a.forget=t :=
  exists_of_annotation t outer ((Tree.annotated_iff_runs edge t outer).mpr h)

end ATree
end P13.MCFG
