import P13.MCFGAnnotatedTree
import Mathlib.Algebra.BigOperators.Fin

/-! Local replacement for the annotated-height proof. -/
namespace P13.MCFG.ATree

open P11.FixedTyping

universe u v w
variable {A : Type u} {N : Type v} {Q : Type w}
variable {G : Grammar A N} {edge : Q → A → Q → Prop} {X : N}
variable {outer : Fin (G.fan X) → Q×Q}
variable (r : Shape A N G.fan X) (hr : r∈G.rules X)
variable (jump : Var (fun i => G.fan (r.child i)) → Q×Q)
variable (rows : ∀ j, LocalRun edge jump (outer j).1 (r.template.body j) (outer j).2)
variable (kids : (i : Fin r.rank) → ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩)

def replaceKids (i : Fin r.rank) (b : ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩) :
    (j : Fin r.rank) → ATree G edge ⟨r.child j,fun k => jump ⟨j,k⟩⟩ :=
  Function.update kids i b

theorem replaceKids_self (i : Fin r.rank) (b : ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩) :
    replaceKids r jump kids i b i=b := Function.update_self _ _ _

theorem replaceKids_other (i j : Fin r.rank) (h : j≠i)
    (b : ATree G edge ⟨r.child i,fun k => jump ⟨i,k⟩⟩) :
    replaceKids r jump kids i b j=kids j := Function.update_of_ne h _ _

def replace (i : Fin r.rank) (b : ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩) :
    ATree G edge ⟨X,outer⟩ :=
  ATree.node r hr jump rows (replaceKids r jump kids i b)

private theorem node_update_sum (i : Fin r.rank)
    (b : ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩)
    (size : {l : Label G Q} → ATree G edge l → ℕ) :
    (∑ k, size (replaceKids r jump kids i b k)) + size (kids i) =
      (∑ k, size (kids k)) + size b := by
  let E := (Finset.univ : Finset (Fin r.rank))
  have he1 := Finset.sum_erase_add E (fun k => size (replaceKids r jump kids i b k))
    (Finset.mem_univ i)
  have he2 := Finset.sum_erase_add E (fun k => size (kids k)) (Finset.mem_univ i)
  have hsame : ∑ k ∈ E.erase i, size (replaceKids r jump kids i b k) =
      ∑ k ∈ E.erase i, size (kids k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [replaceKids_other _ _ _ _ _ (Finset.mem_erase.mp hk).1]
  simp only [replaceKids_self,hsame] at he1
  change (∑ x ∈ E.erase i, size (kids x)) + size (kids i) =
    (∑ x ∈ E, size (kids x)) at he2
  change (∑ k ∈ E, size (replaceKids r jump kids i b k)) + size (kids i) =
    (∑ k ∈ E, size (kids k)) + size b
  omega

theorem nodeWeight (ks : (i : Fin r.rank) → ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩) :
    (ATree.node r hr jump rows ks).weight =
      letters (List.ofFn r.template.body).flatten + ∑ i, (ks i).weight := by
  change (Tree.node r hr fun i => (ks i).forget).weight=_
  rw [Tree.weight,Tree.node_weight,List.sum_ofFn]
  rfl

theorem nodeSize (ks : (i : Fin r.rank) → ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩) :
    (ATree.node r hr jump rows ks).nodes = 1 + ∑ i, (ks i).nodes := by
  change 1 + (List.ofFn (fun i => (ks i).nodes)).sum = _
  rw [List.sum_ofFn]

theorem replace_weight_lt (i : Fin r.rank)
    (b : ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩)
    (hw : b.weight < (kids i).weight) :
    (replace r hr jump rows kids i b).weight < (ATree.node r hr jump rows kids).weight := by
  have hsum := node_update_sum r jump kids i b (@ATree.weight A N Q G edge)
  simp only [replace,nodeWeight]
  omega

theorem replace_nodes_lt (i : Fin r.rank)
    (b : ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩)
    (hw : b.nodes < (kids i).nodes) :
    (replace r hr jump rows kids i b).nodes < (ATree.node r hr jump rows kids).nodes := by
  have hsum := node_update_sum r jump kids i b (@ATree.nodes A N Q G edge)
  simp only [replace,nodeSize]
  omega

theorem replace_eval_eq (i : Fin r.rank)
    (b : ATree G edge ⟨r.child i,fun j => jump ⟨i,j⟩⟩)
    (he : b.eval = (kids i).eval) :
    (replace r hr jump rows kids i b).eval = (ATree.node r hr jump rows kids).eval := by
  have hf : (fun j => (replaceKids r jump kids i b j).eval) = (fun j => (kids j).eval) := by
    funext j
    by_cases hj : j=i
    · subst j
      rw [replaceKids_self,he]
    · rw [replaceKids_other _ _ _ _ _ hj]
  change r.template.eval (fun j => (replaceKids r jump kids i b j).eval) =
    r.template.eval (fun j => (kids j).eval)
  rw [hf]

end P13.MCFG.ATree
