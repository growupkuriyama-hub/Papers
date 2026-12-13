import P13.SortedReconstruction

/-! The exact sample count and length-plus-one charge of Proposition
7.1. The rule table is the realized annotated rule table. -/
namespace P13.SortedLearning.Grammar

universe u v w x z
variable {I : Type u} {O : I→Type v}
variable {M : Signature.{u,v,w,x} O} (G : Grammar.{u,v,w,x,z} M)

theorem witness_count [DecidableEq (O M.root)] (D : Names G) (P : FinitePresentation G)
    (c : O M.root→O M.root) :
    (D.witnesses P c).card ≤ P.labels.card+P.table.card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem witness_length_cost [DecidableEq (O M.root)] (D : Names G) (P : FinitePresentation G)
    (c : O M.root→O M.root) (size : ∀ i, O i→ℕ)
    (preserves : ∀ v, size M.root (c v)=size M.root v)
    (a₀ b₀ U rMax : ℕ)
    (exterior : ∀ i (X : G.Label i) (y : O i),
      size M.root (M.fill (D.context X) y)≤a₀+size i y)
    (operation : ∀ {r src dst} (p : M.Op r src dst) (ys : ∀ j, O (src j)),
      size dst (M.apply p ys)≤b₀+(∑ j, size (src j) (ys j)))
    (short : ∀ i (X : G.Label i), size i (D.name X)≤U)
    (rank : ∀ r∈P.table, r.2.rank≤rMax) :
    (∑ w∈D.witnesses P c,(1+size M.root w))≤
      (P.labels.card+P.table.card)*(1+(a₀+b₀+max 1 rMax*U)) := by
  let S := D.witnesses P c
  let n := a₀+b₀+max 1 rMax*U
  have small (w : O M.root) (hw : w∈S) : size M.root w≤n := by
    change w∈D.witnesses P c at hw
    rw [Names.witnesses,Finset.mem_union] at hw
    rcases hw with h|h
    · obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp h
      rw [Names.labelExample,preserves]
      have hs := (exterior X.1 X.2 (D.name X.2)).trans (Nat.add_le_add_left (short X.1 X.2) _)
      have hU := Nat.mul_le_mul_right U (le_max_left 1 rMax)
      rw [Nat.one_mul] at hU
      dsimp only [n]
      omega
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      rw [Names.ruleExample,preserves]
      have hs := exterior r.1.1 r.1.2 (M.apply r.2.op fun j => D.name (r.2.children j))
      have hp := operation r.2.op (fun j => D.name (r.2.children j))
      have hc : (∑ j : Fin r.2.rank, size (r.2.src j) (D.name (r.2.children j)))≤r.2.rank*U := by
        calc
          _ ≤ ∑ _ : Fin r.2.rank, U := Finset.sum_le_sum (fun j _ => short _ (r.2.children j))
          _ = _ := by simp
      have hrank := Nat.mul_le_mul_right U ((rank r hr).trans (le_max_right 1 rMax))
      dsimp only [n]
      omega
  calc
    _ ≤ ∑ _ ∈ S, (1+n) :=
      Finset.sum_le_sum (fun w hw => Nat.add_le_add_left (small w hw) _)
    _ = S.card*(1+n) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (witness_count G D P c)

end P13.SortedLearning.Grammar
