import P13.SparseLiteralRows
import P13.FanOneRule

/-! A nonempty literal block has a canonical fan-out-one recipe:
single-letter leaves and binary concatenations only. Occurrences can
later be labelled independently when inserted into an old grammar. -/
namespace P13.MCFG.LiteralBlocks
open P11.FixedTyping FreeMonoid

inductive BlockProgram (A : Type*) where
  | literal : A → BlockProgram A
  | concat : BlockProgram A → BlockProgram A → BlockProgram A

namespace BlockProgram

variable {A : Type*}

def spelling : BlockProgram A→Word A
  | .literal a => of a
  | .concat p q => p.spelling*q.spelling

def nodes : BlockProgram A→ℕ
  | .literal _ => 1
  | .concat p q => 1+p.nodes+q.nodes

def fromList (a : A) : List A→BlockProgram A
  | [] => .literal a
  | b::xs => .concat (.literal a) (fromList b xs)

theorem spelling_fromList (a : A) (xs : List A) :
    (fromList a xs).spelling=ofList (a::xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp only [fromList,spelling,ih,ofList_cons]

theorem nodes_fromList (a : A) (xs : List A) :
    (fromList a xs).nodes=2*xs.length+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    simp only [fromList,nodes,ih,List.length_cons]
    omega

noncomputable def make (w : PosWord A) : BlockProgram A := by
  classical
  have hn : w.val.toList≠[] := by
    intro h
    exact w.property ((ofList_toList _).symm.trans (congrArg ofList h))
  exact fromList (w.val.toList.head hn) w.val.toList.tail

theorem make_exact (w : PosWord A) : (make w).spelling=w.val := by
  classical
  rw [make,spelling_fromList,List.head_cons_tail,ofList_toList]

theorem make_cost (w : PosWord A) : (make w).nodes=2*w.val.length-1 := by
  classical
  have hp : 0<w.val.length := Nat.pos_of_ne_zero (length_eq_zero.not.mpr w.property)
  rw [make,nodes_fromList,List.length_tail]
  change 2*(w.val.length-1)+1=2*w.val.length-1
  omega

end BlockProgram

variable {A N : Type*}

/-- Fan-out one, bound one terminal per constant rule and use two
distinct child positions for binary concatenation. The same name
may occur in both positions, but the argument indices are distinct. -/
theorem macro_literal_form (X : N) (a : A) :
    let q := FanOne.shape X [.inl a] (List.cons_ne_nil _ _)
    q.rank=0 ∧ q.template.Ordered ∧ q.template.NonAdjacent ∧
      (List.ofFn q.template.body).flatten=[Sum.inl a] :=
  ⟨rfl,FanOne.shape_ordered _ _ _,FanOne.shape_nonadjacent _ _ _,rfl⟩

theorem macro_concat_form (X Y Z : N) :
    let q := FanOne.shape X ([.inr Y,.inr Z] : List (A⊕N)) (List.cons_ne_nil _ _)
    q.rank=2 ∧ q.template.Ordered ∧ q.template.NonAdjacent ∧
      (∀ i (a : A), Sum.inl a∉q.template.body i) := by
  refine ⟨rfl,FanOne.shape_ordered _ _ _,FanOne.shape_nonadjacent _ _ _,?_⟩
  intro i a
  change (Sum.inl a : Symbol A (fun _ : Fin 2 => 1))∉[Sum.inr ⟨(0 : Fin 2),(0 : Fin 1)⟩,
    Sum.inr ⟨(1 : Fin 2),(0 : Fin 1)⟩]
  simp

end P13.MCFG.LiteralBlocks
