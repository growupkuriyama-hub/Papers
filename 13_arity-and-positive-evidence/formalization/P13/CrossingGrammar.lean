import P13.CrossingExample
import P13.IndependentGoodMCFGLowerBound

/-! The literal grammar in Example 3.7: two independent positive
pair counters and a start rule which interleaves their components. -/
namespace P13.Examples.Crossing
open P11.FixedTyping P13.MCFG
open FreeMonoid

inductive CLabel where
  | start
  | side (which : Bool)
  deriving DecidableEq

def cFan : CLabel→ℕ
  | .start => 1
  | .side _ => 2

def pairLetter (side : Bool) (j : Fin 2) : Letter :=
  if side then (![1,4] : Fin 2→Letter) j else (![0,3] : Fin 2→Letter) j

def pairLeaf (side : Bool) : Shape Letter CLabel cFan (.side side) where
  rank := 0
  child := Fin.elim0
  template := ⟨fun j => [.inl (pairLetter side j)],by intro j; simp,by
    cases side <;> decide⟩

def pairStep (side : Bool) : Shape Letter CLabel cFan (.side side) where
  rank := 1
  child := fun _ => .side side
  template := ⟨fun j => [.inl (pairLetter side j),.inr ⟨0,j⟩],by intro j; simp,by
    cases side <;> decide⟩

def crossingStart : Shape Letter CLabel cFan .start where
  rank := 2
  child := fun i => .side (i==1)
  template := ⟨fun _ => [.inr ⟨0,(0:Fin 2)⟩,.inr ⟨1,(0:Fin 2)⟩,.inl 2,.inr ⟨0,(1:Fin 2)⟩,.inr ⟨1,(1:Fin 2)⟩],
    by intro j; simp,by decide⟩

def grammar : Grammar Letter CLabel where
  fan := cFan
  fan_pos := fun j => by cases j <;> simp [cFan]
  rules
  | .start => {crossingStart}
  | .side s => {pairLeaf s,pairStep s}

private def noTwin {r : ℕ} {ar : Fin r→ℕ} (x y : Symbol Letter ar) : Prop :=
  match x,y with
  | .inr v,.inr w => v.1≠w.1
  | _,_ => True

instance {r : ℕ} {ar : Fin r→ℕ} (x y : Symbol Letter ar) : Decidable (noTwin x y) := by
  cases x <;> cases y <;> unfold noTwin <;> infer_instance

private theorem nonadjacent_of_chain {r d : ℕ} {ar : Fin r→ℕ} (R : Rule Letter d ar)
    (h : ∀ i, (R.body i).Chain' noTwin) : R.NonAdjacent := by
  intro i p q v w he
  have hEq : R.body i=p++Sum.inr v::Sum.inr w::q := by simpa [List.append_assoc] using he
  have H := List.chain'_iff_forall_rel_of_append_cons_cons.mp (h i) hEq
  exact H

theorem grammar_good : grammar.Good := by
  intro X r hr
  cases X with
  | start =>
    change r∈({crossingStart}:Set _) at hr
    obtain rfl := Set.mem_singleton_iff.mp hr
    refine ⟨?_,nonadjacent_of_chain _ ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro i
      fin_cases i; decide
  | side s =>
    change r∈({pairLeaf s,pairStep s}:Set _) at hr
    rcases hr with (rfl|rfl)
    · refine ⟨?_,nonadjacent_of_chain _ ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        cases s <;> fin_cases i <;> decide
    · refine ⟨?_,nonadjacent_of_chain _ ?_⟩
      · intro i
        cases s <;> fin_cases i <;> decide
      · intro i
        cases s <;> fin_cases i <;> decide

private theorem leaf_leg (s : Bool) : pairLeaf s∈grammar.rules (.side s) := Or.inl rfl
private theorem step_leg (s : Bool) : pairStep s∈grammar.rules (.side s) := Or.inr rfl
private theorem start_leg : crossingStart∈grammar.rules .start := rfl

private theorem eval_pair_rec {X : CLabel} (t : Tree grammar X) :
    ∀ (s : Bool) (h : X=.side s), ∃ n>0, ∀ j : Fin 2,
      (t.eval (Fin.cast (congrArg cFan h).symm j)).val.toList=List.replicate n (pairLetter s j) := by
  induction t with
  | @node X r hr kids ih =>
    intro s h
    subst X
    change r∈({pairLeaf s,pairStep s}:Set _) at hr
    rcases hr with (rfl|rfl)
    · refine ⟨1,by decide,fun j => ?_⟩
      rfl
    · obtain ⟨n,hn,hEval⟩ := ih (0:Fin 1) s rfl
      refine ⟨n+1,by omega,fun j => ?_⟩
      change (FreeMonoid.of (pairLetter s j)*((kids (0:Fin 1)).eval j).val*1).toList=_
      simp only [mul_one,FreeMonoid.toList_mul,FreeMonoid.toList_of,List.singleton_append,List.replicate_succ]
      exact congrArg (List.cons (pairLetter s j)) (hEval j)

def pairTree (s : Bool) : ℕ→Tree grammar (.side s)
  | 0 => P13.MCFG.Tree.node (G:=grammar) (pairLeaf s) (leaf_leg s) (fun i => Fin.elim0 i)
  | n+1 => P13.MCFG.Tree.node (G:=grammar) (pairStep s) (step_leg s) (fun _ => pairTree s n)

theorem pairTree_eval (s : Bool) (n : ℕ) (j : Fin 2) :
    ((pairTree s n).eval j).val.toList=List.replicate (n+1) (pairLetter s j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FreeMonoid.of (pairLetter s j)*((pairTree s n).eval j).val*1).toList=_
    simp only [mul_one,FreeMonoid.toList_mul,FreeMonoid.toList_of,List.singleton_append,ih,List.replicate_succ]

private theorem start_parts (kids : ∀ i, Tree grammar (crossingStart.child i)) :
    ((P13.MCFG.Tree.node (G:=grammar) crossingStart start_leg kids).eval (0:Fin 1)).val.toList=
      ((kids (0:Fin 2)).eval (0:Fin 2)).val.toList++((kids (1:Fin 2)).eval (0:Fin 2)).val.toList++[2]++
      ((kids (0:Fin 2)).eval (1:Fin 2)).val.toList++((kids (1:Fin 2)).eval (1:Fin 2)).val.toList := by
  change (((kids (0:Fin 2)).eval (0:Fin 2)).val * (((kids (1:Fin 2)).eval (0:Fin 2)).val *
      (FreeMonoid.of 2 * (((kids (0:Fin 2)).eval (1:Fin 2)).val * (((kids (1:Fin 2)).eval (1:Fin 2)).val * 1))))).toList = _
  simp [List.append_assoc]

theorem crossing_grammar_exact : grammar.positiveLanguage .start rfl=language := by
  ext w
  constructor
  · rintro ⟨t,ht⟩
    cases t with
    | node r hr kids =>
      change r∈({crossingStart}:Set _) at hr
      obtain rfl := Set.mem_singleton_iff.mp hr
      obtain ⟨n,hn,hF⟩ := eval_pair_rec (kids (0:Fin 2)) false rfl
      obtain ⟨m,hm,hT⟩ := eval_pair_rec (kids (1:Fin 2)) true rfl
      refine ⟨n,m,hn,hm,?_⟩
      have hRoot : ((P13.MCFG.Tree.node (G:=grammar) crossingStart start_leg kids).eval (0:Fin 1)).val=w := ht
      rw [←hRoot,start_parts]
      have hF' (i : Fin 2) : ((kids (0:Fin 2)).eval i).val.toList=List.replicate n (pairLetter false i) := hF i
      have hT' (i : Fin 2) : ((kids (1:Fin 2)).eval i).val.toList=List.replicate m (pairLetter true i) := hT i
      simp [hF',hT',pairLetter,word]
  · rintro ⟨n,m,hn,hm,hw⟩
    let kids : ∀ i, Tree grammar (crossingStart.child i) :=
      fun i => pairTree (i==(1:Fin 2)) (if i==(1:Fin 2) then m-1 else n-1)
    refine ⟨P13.MCFG.Tree.node (G:=grammar) crossingStart start_leg kids,?_⟩
    apply FreeMonoid.toList.injective
    change ((P13.MCFG.Tree.node (G:=grammar) crossingStart start_leg kids).eval (0:Fin 1)).val.toList=w.toList
    rw [hw,start_parts]
    have hn' : n-1+1=n := Nat.sub_add_cancel hn
    have hm' : m-1+1=m := Nat.sub_add_cancel hm
    change ((pairTree false (n-1)).eval (0:Fin 2)).val.toList++
      ((pairTree true (m-1)).eval (0:Fin 2)).val.toList++[2]++
      ((pairTree false (n-1)).eval (1:Fin 2)).val.toList++
      ((pairTree true (m-1)).eval (1:Fin 2)).val.toList=word n m
    simp [pairTree_eval,hn',hm',pairLetter,word]

end P13.Examples.Crossing
