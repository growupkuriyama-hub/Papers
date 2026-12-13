import P13.FrameContexts

/-! Use an arbitrary positive-gap tuple context as a unary
good MCFG template. This is the outermost layer of an induced
context when one child is varied in the sorted learning test. -/
namespace P13.MCFG.ContextTemplates
open P11.FixedTyping P13.Completion P13.TupleContext MCFG.TreeFrame

variable {A : Type*} {d : ℕ}

abbrev oneChild (d : ℕ) (_ : Fin 1) := d

def tokenSymbol : Token A d→Symbol A (oneChild d)
  | .letter a => .inl a
  | .hole i => .inr ⟨0,i⟩

def symbols (E : TupleContext A d) : List (Symbol A (oneChild d)) :=
  (contextTokens E).map tokenSymbol

private theorem readTokens (ps : List (Token A d)) :
    readVars (ps.map tokenSymbol)=(headIds ps).map (fun i => (⟨0,i⟩ : Var (oneChild d))) := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    cases z with
    | letter a => exact ih
    | hole i => exact congrArg (⟨0,i⟩::·) ih

private theorem ids_of_text (p : List A) :
    headIds (p.map (Token.letter : A→Token A d))=[] := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

private theorem ids_flatten (p : List (List (Token A d))) :
    headIds p.flatten=(p.map headIds).flatten := by
  induction p with
  | nil => rfl
  | cons q p ih => simp only [List.flatten_cons,hole_ids_append,List.map_cons,ih]

private theorem flat_singletons {U : Type*} (p : List U) : (p.map (·::[])).flatten=p := by
  induction p with
  | nil => rfl
  | cons q p ih => exact congrArg (q::·) ih

theorem context_token_ids (E : TupleContext A d) :
    headIds (contextTokens E)=List.finRange d := by
  simp only [contextTokens,hole_ids_append,ids_of_text,List.nil_append,List.append_nil,ids_flatten,
    List.map_ofFn,Function.comp_def,headIds]
  exact (congrArg List.flatten (List.map_ofFn (id : Fin d→Fin d) (·::[])).symm).trans
    (flat_singletons (List.finRange d))

theorem symbols_vars (E : TupleContext A d) :
    readVars (symbols E)=enumerate (oneChild d) := by
  rw [symbols,readTokens,context_token_ids,←List.ofFn_id,List.map_ofFn]
  simp only [enumerate,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    List.flatten_cons,List.flatten_nil,List.append_nil,Function.comp_def]
  rfl

theorem symbols_positive (E : TupleContext A d) (hd : 0<d) : symbols E≠[] := by
  intro h
  have ht := List.map_eq_nil_iff.mp h
  have he := context_token_ids E
  rw [ht,headIds] at he
  have hl := congrArg List.length he
  simp only [List.length_nil,List.length_finRange] at hl
  omega

def contextRule (E : TupleContext A d) (hd : 0<d) : Rule A 1 (oneChild d) where
  body _ := symbols E
  positive _ := symbols_positive E hd
  linear := by
    simp only [List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [symbols_vars]

theorem ordered (E : TupleContext A d) (hd : 0<d) : (contextRule E hd).Ordered := by
  intro i
  have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
  subst i
  simp only [contextRule,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,
    symbols_vars,enumerate]
  apply List.filter_eq_self.mpr
  intro v hv
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  rfl

theorem context_spell (x : Tuple A d) (ps : List (Token A d)) :
    spell (fun _ : Fin 1 => x) (ps.map tokenSymbol)=spelling x ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;>
      change _ * spell (fun _ : Fin 1 => x) (ps.map tokenSymbol)=_ * spelling x ps <;> rw [ih] <;> rfl

theorem context_eval (E : TupleContext A d) (hd : 0<d) (x : Tuple A d) :
    ((contextRule E hd).eval (fun _ : Fin 1 => x) 0).val=E.fill x := by
  change spell (fun _ : Fin 1 => x) (symbols E)=_
  rw [symbols,context_spell,tokens_spell_fill]

private theorem followed_letters (cs : List A) :
    Followed (cs.map (Token.letter : A→Token A d)) := by
  induction cs with
  | nil => trivial
  | cons _ _ ih => exact ih

private theorem followed_block (i : Fin d) (cs : List A) (hne : cs≠[]) :
    Followed (Token.hole i::cs.map Token.letter) := by
  cases cs with
  | nil => exact (hne rfl).elim
  | cons c cs =>
    exact ⟨⟨c,cs.map Token.letter,rfl⟩,followed_letters (c::cs)⟩

private theorem followed_flat (q : List (List (Token A d))) (hq : ∀ p∈q, Followed p) :
    Followed q.flatten := by
  induction q with
  | nil => trivial
  | cons z q ih =>
    rw [List.flatten_cons]
    exact Followed.append (hq z List.mem_cons_self)
      (ih (fun p hp => hq p (List.mem_cons_of_mem _ hp)))

private theorem separated_of_followed (p : List (Token A d)) (hp : Followed p) :
    Separated p := by
  induction p with
  | nil => exact List.chain'_nil
  | cons a p ih =>
    apply List.chain'_cons'.mpr
    cases a with
    | letter c => exact ⟨fun y _ => .inl ⟨c,rfl⟩,ih hp⟩
    | hole i =>
      obtain ⟨⟨c,cs,hc⟩,ht⟩ := hp
      refine ⟨?_,ih ht⟩
      intro y hy
      rw [hc] at hy
      have hy' : y=.letter c := (show Token.letter c=y from by simpa using hy).symm
      exact .inr ⟨c,hy'⟩

theorem context_tokens_separated (E : TupleContext A d) (a : A) (hd : 0<d) :
    Separated (contextTokens E) := by
  cases d with
  | zero => omega
  | succ h =>
    let gap (i : Fin h) := (E.afterHole i.castSucc).toList
    let part (i : Fin h) := Token.hole i.castSucc::(gap i).map Token.letter
    let r := E.right.toList
    have hh : E.afterHole (Fin.last h)=1 := by
      unfold TupleContext.afterHole
      rw [dif_neg (by simp)]
    have he : contextTokens E++[Token.letter a] =
        E.left.toList.map Token.letter ++ (List.ofFn part).flatten ++
          (Token.hole (Fin.last h)::(r++[a]).map Token.letter) := by
      unfold contextTokens
      rw [List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.flatten_singleton]
      simp only [hh,part,gap,r,FreeMonoid.toList_one,List.map_nil,List.map_append,List.map_cons,
        List.cons_append,List.nil_append,List.append_assoc]
    have hMid : Followed (List.ofFn part).flatten := by
      apply followed_flat
      intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      apply followed_block
      intro hu
      have hi : i.val < h := i.isLt
      change (E.afterHole i.castSucc).toList=[] at hu
      simp only [TupleContext.afterHole,Nat.add_sub_cancel,Fin.coe_castSucc,dif_pos hi] at hu
      exact (E.gaps i).property ((FreeMonoid.ofList_toList _).symm.trans (congrArg FreeMonoid.ofList hu))
    have hRight := followed_block (Fin.last h) (r++[a]) (by simp)
    have hAll : Followed (contextTokens E++[Token.letter a]) :=
      he.symm ▸ Followed.append (Followed.append (followed_letters _) hMid) hRight
    exact (separated_of_followed _ hAll).left_of_append

theorem nonadjacent (E : TupleContext A d) (a : A) (hd : 0<d) :
    (contextRule E hd).NonAdjacent := by
  intro i p q v w hh
  change (contextTokens E).map tokenSymbol=p++[Sum.inr v,Sum.inr w]++q at hh
  let R : Symbol A (oneChild d)→Symbol A (oneChild d)→Prop :=
    fun a b => (∃ x, a=Sum.inl x) ∨ (∃ x, b=Sum.inl x)
  have hSep : ((contextTokens E).map tokenSymbol).Chain' R :=
    List.chain'_map_of_chain' _ (fun a b h => by
      rcases h with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact .inl ⟨x,rfl⟩
      · exact .inr ⟨x,rfl⟩) (context_tokens_separated E a hd)
  have hImpossible : R (.inr v) (.inr w) := by
    apply (List.chain'_iff_forall_rel_of_append_cons_cons.mp hSep)
    rw [List.append_assoc] at hh
    exact hh
  rcases hImpossible with ⟨_,he⟩|⟨_,he⟩ <;> cases he

end P13.MCFG.ContextTemplates
