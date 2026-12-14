import P13.BooleanDecoratedRuns
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-! An explicit finite edge table for the counter, retaining
parallel outgoing arrows even when they erase to the same letter. -/
namespace P13.BooleanComparison
open P11.FixedTyping

variable {A : Type*} {n : ℕ} (u : Fin n→PosWord A)

def blockStateEquiv :
    (Fin (n+1) ⊕ ((j : Fin n) × {i : Fin (word u j).length // Nat.lt 0 i.val})) ≃ BlockState u where
  toFun
    | .inl b => .boundary b
    | .inr ⟨j,⟨i,hi⟩⟩ => .inside j i hi
  invFun
    | .boundary b => .inl b
    | .inside j i hi => .inr ⟨j,⟨i,hi⟩⟩
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

instance finiteBlockState : Fintype (BlockState u) := by
  letI (j : Fin n) : Fintype {i : Fin (word u j).length // Nat.lt 0 i.val} := by
    letI : DecidablePred (fun (i : Fin (word u j).length) => Nat.lt 0 i.val) :=
      fun i => Nat.decLt 0 i.val
    exact Fintype.subtype (Finset.univ.filter (fun (i : Fin (word u j).length) => Nat.lt 0 i.val)) (by simp)
  exact Fintype.ofEquiv _ (blockStateEquiv u)

instance blockDecidableEq : DecidableEq (BlockState u) :=
  fun p q => decidable_of_iff ((blockStateEquiv u).symm p=(blockStateEquiv u).symm q)
    ((blockStateEquiv u).symm.injective.eq_iff)

def firstEdge (b : Fin (n+1)) (j : Fin n) : Option (EdgeLetter A n × BlockState u) :=
  if b.val≤j.val then
    if h : 1<(word u j).length then
      some (((word u j)[0]'(word_pos u j), none),.inside j ⟨1,h⟩ Nat.one_pos)
    else some (((word u j)[0]'(word_pos u j),some j),.boundary j.castSucc)
  else none

def nextEdges : BlockState u → List (EdgeLetter A n × BlockState u)
  | .boundary b => (List.ofFn (firstEdge u b)).filterMap id
  | .inside j i hp =>
    if h : i.val+1<(word u j).length then
      [(((word u j)[i.val],none),.inside j ⟨i.val+1,h⟩ (Nat.succ_pos _))]
    else [(((word u j)[i.val],some j),.boundary j.castSucc)]

theorem first_edge (b : Fin (n+1)) (j : Fin n) {z : EdgeLetter A n × BlockState u}
    (h : firstEdge u b j=some z) : decoratedEdge u (.boundary b) z.1 z.2 := by
  unfold firstEdge at h
  split at h
  · rename_i hb
    split at h
    · rename_i hL
      injection h with hZ
      subst z
      exact .enter b j hb hL
    · rename_i hL
      injection h with hZ
      subst z
      have hp := word_pos u j
      exact .one b j hb (by omega)
  · cases h

theorem next_exact (p q : BlockState u) (a : EdgeLetter A n) :
    (a,q)∈nextEdges u p ↔ decoratedEdge u p a q := by
  constructor
  · intro h
    cases p with
    | boundary b =>
      obtain ⟨x,hX,hE⟩ := List.mem_filterMap.mp h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hX
      exact first_edge u b j hE
    | inside j i hp =>
      simp only [nextEdges] at h
      split at h
      · rename_i hn
        have he := List.mem_singleton.mp h
        rw [Prod.mk.inj he |>.1,Prod.mk.inj he |>.2]
        exact .advance j i hp hn
      · rename_i hn
        have he := List.mem_singleton.mp h
        rw [Prod.mk.inj he |>.1,Prod.mk.inj he |>.2]
        have hi := i.isLt
        exact .finish j i hp (by omega)
  · rcases a with ⟨a,e⟩
    intro h
    unfold decoratedEdge at h
    cases h with
    | one b j hb hn =>
      apply List.mem_filterMap.mpr
      refine ⟨firstEdge u b j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
      simp [firstEdge,hb,hn]
    | enter b j hb hn =>
      apply List.mem_filterMap.mpr
      refine ⟨firstEdge u b j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
      simp [firstEdge,hb,hn]
    | finish j i hp hn => simp [nextEdges,hn]
    | advance j i hp hn => simp [nextEdges,hn]

instance decDecoratedEdge [DecidableEq A] (p q : BlockState u) (a : EdgeLetter A n) :
    Decidable (decoratedEdge u p a q) :=
  decidable_of_iff ((a,q) ∈ nextEdges u p) (next_exact u p q a)

end P13.BooleanComparison
