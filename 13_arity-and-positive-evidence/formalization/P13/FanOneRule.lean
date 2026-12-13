import P13.MCFGHeight
import P13.LowerGrammarRank

/-! A positive CFG right-hand side is a fan-out-one MCFG
template. Repeated occurrences of the same nonterminal yield
distinct formal variables, in their original left-to-right order. -/
namespace P13.MCFG.FanOne
open P11.FixedTyping

variable {A N : Type*}

def children : List (A⊕N) → List N
  | [] => []
  | .inl _::xs => children xs
  | .inr X::xs => X::children xs

theorem children_rank (xs : List (A⊕N)) : (children xs).length=P13.Lower.rhsRank xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [children,P13.Lower.rhsRank,ih,Nat.add_comm]

abbrev unary (_ : Fin k) := 1

private def shiftVar {n : ℕ} (v : Var (unary (k:=n))) : Var (unary (k:=n+1)) :=
  ⟨v.1.succ,v.2⟩

private def shift {n : ℕ} : Symbol A (unary (k:=n)) → Symbol A (unary (k:=n+1)) :=
  Sum.map id shiftVar

def body : (xs : List (A⊕N)) → List (Symbol A (unary (k:=(children xs).length)))
  | [] => []
  | .inl a::xs => Sum.inl a::body xs
  | .inr _::xs => Sum.inr ⟨(0 : Fin ((children xs).length+1)),0⟩::(body xs).map shift

theorem body_length (xs : List (A⊕N)) : (body xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [body,ih]

private theorem vars_shift {n : ℕ} (xs : List (Symbol A (unary (k:=n)))) :
    readVars (xs.map shift)=(readVars xs).map shiftVar := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | inl a => exact ih
    | inr v => exact congrArg (shiftVar v::·) ih

private theorem enumerate_unary (n : ℕ) :
    enumerate (unary (k:=n))=List.ofFn (fun i : Fin n => (⟨i,0⟩ : Var unary)) := by
  simp only [enumerate,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append]
  have h (xs : List (Var (unary (k:=n)))) : (xs.map (·::[])).flatten=xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (a::·) ih
  simpa only [List.map_ofFn,Function.comp_def] using h (List.ofFn fun i : Fin n => (⟨i,0⟩ : Var unary))

theorem body_readVars (xs : List (A⊕N)) :
    readVars (body xs)=List.ofFn (fun i : Fin (children xs).length => (⟨i,0⟩ : Var unary)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | inl a => exact ih
    | inr X =>
      simp only [body,children,List.length_cons,readVars,vars_shift,ih,List.map_ofFn,Function.comp_def,
        List.ofFn_succ]
      rfl

def shape (X : N) (xs : List (A⊕N)) (hp : xs≠[]) : Shape A N (fun _ => 1) X where
  rank := (children xs).length
  child := fun i => (children xs)[i.val]
  template :=
    { body := fun _ => body xs
      positive := fun _ h => hp (List.length_eq_zero_iff.mp ((body_length xs).symm.trans
        (congrArg List.length h)))
      linear := by
        simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
        rw [body_readVars,enumerate_unary] }

theorem shape_rank (X : N) (xs : List (A⊕N)) (hp : xs≠[]) :
    (shape X xs hp).rank=P13.Lower.rhsRank xs := children_rank xs

private theorem nodup_var_list (n : ℕ) :
    (List.ofFn (fun i : Fin n => (⟨i,0⟩ : Var unary))).Nodup := by
  rw [List.nodup_ofFn]
  exact fun _ _ he => congrArg Sigma.fst he

theorem shape_ordered (X : N) (xs : List (A⊕N)) (hp : xs≠[]) : (shape X xs hp).template.Ordered := by
  classical
  intro i
  change (readVars (List.ofFn (fun _ : Fin 1 => body xs)).flatten).filter _ = _
  simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,body_readVars]
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup ((nodup_var_list _).filter _) (by simp)).mpr
  intro v
  simp only [List.mem_filter,List.mem_ofFn,List.mem_singleton,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,rfl⟩,rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨i,rfl⟩,rfl⟩

private theorem vars_append {n : ℕ} (u v : List (Symbol A (unary (k:=n)))) :
    readVars (u++v)=readVars u++readVars v := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [readVars,ih]

theorem shape_nonadjacent (X : N) (xs : List (A⊕N)) (hp : xs≠[]) :
    (shape X xs hp).template.NonAdjacent := by
  intro j p q v w hh he
  have hn := nodup_var_list (children xs).length
  rw [←body_readVars] at hn
  change body xs=p++[.inr v,.inr w]++q at hh
  rw [hh,vars_append,vars_append] at hn
  simp only [readVars,List.append_assoc,List.cons_append,List.nil_append] at hn
  have hN := (List.nodup_append.mp hn).2.1
  rw [List.nodup_cons] at hN
  have hev : v=w := by
    cases v with
    | mk i a =>
      cases w with
      | mk j b =>
        change i=j at he
        cases he
        exact congrArg (Sigma.mk i) (Subsingleton.elim a b)
  exact hN.1 (hev.symm ▸ List.mem_cons_self)

theorem spell_shift {n : ℕ} (x : (i : Fin (n+1)) → Tuple A 1)
    (xs : List (Symbol A (unary (k:=n)))) :
    spell x (xs.map shift)=spell (fun i => x i.succ) xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih => simp only [List.map_cons,spell_cons,ih]; cases z <;> rfl

theorem body_spell_cons_left (xs : List (A⊕N)) (a : A)
    (x : Fin (children xs).length→Tuple A 1) :
    spell x (body (.inl a::xs))=FreeMonoid.of a*spell x (body xs) := rfl

theorem body_spell_cons_right (xs : List (A⊕N)) (n : N)
    (x : Fin (children (.inr n::xs)).length→Tuple A 1) :
    spell x (body (.inr n::xs))=(x (0 : Fin ((children xs).length+1)) 0).val*spell (fun i => x i.succ) (body xs) := by
  change (x (0 : Fin ((children xs).length+1)) 0).val*spell x ((body xs).map shift)=_
  rw [spell_shift]

end P13.MCFG.FanOne
