import P13.SparseBlockProgram
import P13.MCFGResetCost

/-! The checked literal-block recipe as a genuine native grammar. The
finite sparse presentation will use only the subprograms of its actual
blocks; the universal grammar here supplies the local semantic facts. -/
namespace P13.MCFG.LiteralBlocks.BlockProgram
open P11.FixedTyping FreeMonoid

variable {A : Type*}

def rule (p : BlockProgram A) : Shape A (BlockProgram A) (fun _ => 1) p :=
  match p with
  | .literal a => FanOne.shape (BlockProgram.literal a) ([.inl a] : List (A⊕BlockProgram A)) (List.cons_ne_nil _ _)
  | .concat l r => FanOne.shape (BlockProgram.concat l r) ([.inr l,.inr r] : List (A⊕BlockProgram A)) (List.cons_ne_nil _ _)

def grammar (A : Type*) : Grammar A (BlockProgram A) where
  fan := fun _ => 1
  fan_pos := fun _ => Nat.one_pos
  rules := fun p => {q | q=rule p}

theorem legal (p : BlockProgram A) : rule p∈(grammar A).rules p := rfl

theorem grammar_good : (grammar A).Good := by
  intro X q hq
  change q=rule X at hq
  subst q
  cases X with
  | literal a => exact ⟨FanOne.shape_ordered _ _ (List.cons_ne_nil _ _),FanOne.shape_nonadjacent _ _ (List.cons_ne_nil _ _)⟩
  | concat l r => exact ⟨FanOne.shape_ordered _ _ (List.cons_ne_nil _ _),FanOne.shape_nonadjacent _ _ (List.cons_ne_nil _ _)⟩

theorem rank_le (p : BlockProgram A) : (rule p).rank≤2 := by cases p <;> simp [rule,FanOne.shape,FanOne.children]

def concatKids {l r : BlockProgram A} (p : Tree (grammar A) l) (q : Tree (grammar A) r) :
    ∀ i : Fin 2, Tree (grammar A) ((rule (.concat l r)).child i) :=
  Fin.cases (motive:=fun i => Tree (grammar A) ((rule (.concat l r)).child i))
    p (fun j => Fin.cases q (fun i => Fin.elim0 i) j)

def derive : (p : BlockProgram A) → Tree (grammar A) p
  | .literal a => .node (rule (.literal a)) (legal _) (fun i => Fin.elim0 i)
  | .concat l r => .node (rule (.concat l r)) (legal _) (concatKids (derive l) (derive r))

theorem derivation_deterministic {p : BlockProgram A} (t : Tree (grammar A) p) :
    (t.eval (0 : Fin 1)).val=p.spelling := by
  induction t with
  | @node p q hq kids ih =>
    change q=rule p at hq
    subst q
    cases p with
    | literal a =>
      change of a*1=of a
      exact mul_one _
    | concat l r =>
      change ((kids (0 : Fin 2)).eval (0 : Fin 1)).val*
        (((kids (1 : Fin 2)).eval (0 : Fin 1)).val*1)=l.spelling*r.spelling
      rw [mul_one]
      exact congrArg₂ (·*·) (ih (0 : Fin 2)) (ih (1 : Fin 2))

theorem derives_exact (w : PosWord A) :
    ((derive (make w)).eval (0 : Fin 1)).val=w.val :=
  (derivation_deterministic _).trans (make_exact w)

theorem derive_nodes (p : BlockProgram A) : (derive p).nodes=p.nodes := by
  induction p with
  | literal _ => rfl
  | concat l r hl hr =>
    change 1+(List.ofFn (fun j : Fin 2 => (concatKids (derive l) (derive r) j).nodes)).sum=_
    simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,concatKids,
      Fin.cases_zero,Fin.cases_succ,Nat.add_zero,nodes,hl,hr,Nat.add_assoc]


inductive Contains : BlockProgram A → BlockProgram A → Prop
  | self (p) : Contains p p
  | left {p l r} : Contains p l → Contains p (.concat l r)
  | right {p l r} : Contains p r → Contains p (.concat l r)

theorem derive_contains {p b : BlockProgram A} (h : Contains p b) :
    Uses (rule p) (derive b) := by
  induction h with
  | self =>
    cases p <;> simp only [derive] <;> exact Uses.root _ _
  | @left l r _ ih =>
    simp only [derive]
    exact @Uses.down A (BlockProgram A) (grammar A) p (rule p) (.concat l r)
      (rule (.concat l r)) (legal _) (concatKids (derive l) (derive r)) (0 : Fin 2) ih
  | @right l r _ ih =>
    simp only [derive]
    exact @Uses.down A (BlockProgram A) (grammar A) p (rule p) (.concat l r)
      (rule (.concat l r)) (legal _) (concatKids (derive l) (derive r)) (1 : Fin 2) ih

theorem block_marked {p : BlockProgram A} (w : PosWord A) (h : Contains p (make w)) :
    ∃ t : Tree (grammar A) (make w), Uses (rule p) t ∧
      (t.eval (0 : Fin 1)).val=w.val ∧ t.nodes=2*w.val.length-1 :=
  ⟨derive _,derive_contains h,derives_exact w,(derive_nodes _).trans (make_cost w)⟩

end P13.MCFG.LiteralBlocks.BlockProgram
