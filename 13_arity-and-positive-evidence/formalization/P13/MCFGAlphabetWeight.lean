import P13.MCFGResetCost

/-! A commutative weight on terminal letters. The original MCFG
evaluation and its preorder trace of rule-local literals have exactly
the same aggregate weights for every weighting, even across crossing
components. This is the algebraic part of the Parikh shadow proof. -/
namespace P13.MCFG
open P11.FixedTyping P13.TupleContext FreeMonoid

variable {A N : Type*} {rank d : ℕ} {arity : Fin rank→ℕ}

def wordWeight (weight : A→ℕ) (w : Word A) : ℕ :=
  (w.toList.map weight).sum

theorem wordWeight_mul (weight : A→ℕ) (a b : Word A) :
    wordWeight weight (a*b)=wordWeight weight a+wordWeight weight b := by
  simp only [wordWeight,toList_mul,List.map_append,List.sum_append]

def literalWord (p : List (Symbol A arity)) : List A :=
  p.filterMap (fun a => a.elim some (fun _ => none))

private theorem wordWeight_prod (weight : A→ℕ) (ws : List (Word A)) :
    wordWeight weight ws.prod=(ws.map (wordWeight weight)).sum := by
  induction ws with
  | nil => rfl
  | cons a ws ih => rw [List.prod_cons,wordWeight_mul,ih,List.map_cons,List.sum_cons]

theorem spell_alphabet_weight (weight : A→ℕ) (xs : ∀ i, Tuple A (arity i))
    (p : List (Symbol A arity)) :
    wordWeight weight (spell xs p)=
      ((literalWord p).map weight).sum+
        ((readVars p).map fun v => wordWeight weight (xs v.1 v.2).val).sum := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    cases z with
    | inl a =>
      rw [spell_cons,wordWeight_mul,ih]
      simp only [literalWord,List.filterMap_cons,Sum.elim_inl,List.map_cons,List.sum_cons,readVars,Nat.add_assoc]
      rfl
    | inr v =>
      rw [spell_cons,wordWeight_mul,ih]
      simp only [literalWord,List.filterMap_cons,Sum.elim_inr,readVars,List.map_cons,List.sum_cons,
        Symbol.render,Nat.add_left_comm]

def tupleWeight (weight : A→ℕ) (x : Tuple A d) : ℕ :=
  (List.ofFn fun i => wordWeight weight (x i).val).sum

private theorem sum_flat {xs : List (List ℕ)} : xs.flatten.sum=(xs.map List.sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatten_cons,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem map_flat {B C : Type*} (f : B→C) (xs : List (List B)) :
    xs.flatten.map f=(xs.map (List.map f)).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatten_cons,List.map_append,List.map_cons,ih]

theorem sum_rule_alphabet_weight (weight : A→ℕ) (r : Rule A d arity)
    (xs : ∀ i, Tuple A (arity i)) :
    tupleWeight weight (r.eval xs)=
      ((literalWord (List.ofFn r.body).flatten).map weight).sum+
        (List.ofFn fun i => tupleWeight weight (xs i)).sum := by
  have hW : tupleWeight weight (r.eval xs)=wordWeight weight (spell xs (List.ofFn r.body).flatten) := by
    simp only [spell_flatten,wordWeight_prod,List.map_map,List.map_ofFn,Function.comp_def,
      tupleWeight,Rule.eval]
  rw [hW,spell_alphabet_weight,(r.linear.map (fun v => wordWeight weight (xs v.1 v.2).val)).sum_eq]
  simp only [enumerate,map_flat,sum_flat,List.map_ofFn,Function.comp_def,tupleWeight]

def traversalLiterals {G : Grammar A N} : ∀ {X}, Tree G X → List A
  | _, .node r _ kids =>
    literalWord (List.ofFn r.template.body).flatten ++ (List.ofFn fun i => traversalLiterals (kids i)).flatten

theorem traversalLiteral_weight {G : Grammar A N} {X : N} (weight : A→ℕ) (t : Tree G X) :
    ((traversalLiterals t).map weight).sum=tupleWeight weight t.eval := by
  induction t with
  | node p hp kids ih =>
    rw [Tree.eval,sum_rule_alphabet_weight]
    simp only [traversalLiterals,List.map_append,List.sum_append,map_flat,sum_flat,List.map_ofFn,Function.comp_def,ih]

theorem traversal_wordWeight {G : Grammar A N} {X : N} (weight : A→ℕ) (t : Tree G X) (h : G.fan X=1) :
    wordWeight weight (ofList (traversalLiterals t))=wordWeight weight (t.eval (Fin.cast h.symm 0)).val := by
  have he := traversalLiteral_weight weight t
  rw [show wordWeight weight (ofList (traversalLiterals t))=((traversalLiterals t).map weight).sum by
    simp only [wordWeight,FreeMonoid.toList_ofList],he]
  unfold tupleWeight
  have hList : (List.ofFn fun i => wordWeight weight (t.eval i).val)=[wordWeight weight (t.eval (Fin.cast h.symm 0)).val] := by
    apply List.ext_getElem
    · simp [h]
    · intro i h₁ h₂
      simp only [List.getElem_ofFn,List.getElem_singleton]
      apply congrArg (fun i => wordWeight weight (t.eval i).val)
      apply Fin.ext
      exact Nat.lt_one_iff.mp (List.length_singleton ▸ h₂)
  rw [hList,List.sum_singleton]

end P13.MCFG
