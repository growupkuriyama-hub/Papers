import P13.TemplateLiteralBlocks

/-! Sparse conversion, local row layer: replace each maximal nonempty
literal block by a single positive token. Decoding does not change
the old variables, their order, or the number of literal letters. -/
namespace P13.MCFG.LiteralBlocks
open P11.FixedTyping FreeMonoid

variable {A : Type*} {r d : ℕ} {ar : Fin r→ℕ}

abbrev PackedSymbol (A : Type*) {r : ℕ} (ar : Fin r→ℕ) := PosWord A ⊕ Var ar

noncomputable def packWord (w : Word A) : List (PackedSymbol A ar) := by
  classical
  exact if h : w=1 then [] else [.inl ⟨w,h⟩]

noncomputable def packRow (row : List (Symbol A ar)) : List (PackedSymbol A ar) :=
  let E := encode row
  packWord E.first ++ E.following.flatMap (fun v => Sum.inr v.1 :: packWord v.2)

def emit (p : PackedSymbol A ar) : List (Symbol A ar) :=
  match p with
  | .inl w => w.val.toList.map Sum.inl
  | .inr v => [.inr v]

theorem emit_ne_nil (p : PackedSymbol A ar) : emit p≠[] := by
  cases p with
  | inl w =>
    intro h
    have hl := List.map_eq_nil_iff.mp h
    exact w.property ((ofList_toList _).symm.trans (congrArg ofList hl))
  | inr _ => exact List.cons_ne_nil _ _

theorem unpackWord (w : Word A) : (packWord (ar:=ar) w).flatMap emit=w.toList.map Sum.inl := by
  classical
  by_cases h : w=1 <;> simp [packWord,h,emit]

theorem unpackRow (row : List (Symbol A ar)) :
    (packRow row).flatMap emit=row := by
  rw [←decode_encode row]
  -- Unfold only the displayed packed list, not the input row after decoding.
  conv_lhs => rw [decode_encode]
  unfold packRow decode
  rw [List.flatMap_append,unpackWord,List.flatMap_assoc]
  congr 1
  apply List.flatMap_congr
  intro q _
  simp [emit,unpackWord]

theorem packRow_ne_nil (row : List (Symbol A ar)) (hp : row≠[]) : packRow row≠[] := by
  intro h
  exact hp ((unpackRow row).symm.trans (h ▸ rfl))

def blockTokens (ps : List (PackedSymbol A ar)) : ℕ :=
  (ps.filterMap fun p => p.elim some (fun _ => none)).length

private theorem blockTokens_append (ps qs : List (PackedSymbol A ar)) :
    blockTokens (ps++qs)=blockTokens ps+blockTokens qs := by
  simp only [blockTokens,List.filterMap_append,List.length_append]

private theorem blockTokens_inr (v : Var ar) (ps : List (PackedSymbol A ar)) :
    blockTokens (Sum.inr v::ps)=blockTokens ps := rfl

theorem packWord_count (w : Word A) : blockTokens (packWord (ar:=ar) w)≤1 := by
  classical
  by_cases h : w=1 <;> simp [packWord,h,blockTokens]

theorem packRow_count (row : List (Symbol A ar)) :
    blockTokens (packRow row)≤1+(readVars row).length := by
  unfold packRow
  rw [blockTokens_append,←variables_eq]
  have hTail (q : List (Var ar × Word A)) :
      blockTokens (q.flatMap (fun v => Sum.inr v.1 :: packWord v.2))≤q.length := by
    induction q with
    | nil => exact le_rfl
    | cons v q ih =>
      rw [List.flatMap_cons,blockTokens_append,blockTokens_inr,List.length_cons]
      have h := packWord_count (ar:=ar) v.2
      omega
  have h := packWord_count (ar:=ar) (encode row).first
  simp only [List.length_map]
  exact Nat.add_le_add h (hTail (encode row).following)

theorem packRule_count (p : Rule A d ar) (f : ℕ)
    (hOut : d≤f) (hIn : ∀ j, ar j≤f) :
    (∑ i, blockTokens (packRow (p.body i)))≤f*r+f := by
  refine (Finset.sum_le_sum (fun i _ => (packRow_count (p.body i)).trans_eq
    (block_count (p.body i)).symm)).trans ?_
  exact entire_block_cap p f hOut hIn

def oldVars (ps : List (PackedSymbol A ar)) : List (Var ar) :=
  ps.filterMap (fun p => p.elim (fun _ => none) some)

def blockLetters (ps : List (PackedSymbol A ar)) : ℕ :=
  (ps.map (fun p => p.elim (fun w => w.val.length) (fun _ => 0))).sum

private theorem vars_lit (xs : List A) : readVars (xs.map (Sum.inl : A→Symbol A ar))=[] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem letters_lit (xs : List A) : letters (xs.map (Sum.inl : A→Symbol A ar))=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 1+letters (xs.map Sum.inl)=xs.length+1
    omega

private theorem vars_add (x y : List (Symbol A ar)) : readVars (x++y)=readVars x++readVars y := by
  induction x with
  | nil => rfl
  | cons z x ih => cases z <;> simp only [List.cons_append,readVars,ih]

private theorem letters_add (x y : List (Symbol A ar)) : letters (x++y)=letters x+letters y := by
  induction x with
  | nil => simp [letters]
  | cons z x ih => cases z <;> simp [letters,ih,Nat.add_assoc]

theorem oldVars_emit (ps : List (PackedSymbol A ar)) :
    readVars (ps.flatMap emit)=oldVars ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,vars_add,ih]
    cases p with
    | inl w => simp [emit,vars_lit,oldVars]
    | inr v => rfl

theorem blockLetters_emit (ps : List (PackedSymbol A ar)) :
    letters (ps.flatMap emit)=blockLetters ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,letters_add,ih]
    cases p with
    | inl w =>
      change letters (w.val.toList.map Sum.inl)+blockLetters ps = w.val.length+blockLetters ps
      rw [letters_lit]
      rfl
    | inr v => rfl

theorem packRow_vars (p : List (Symbol A ar)) : oldVars (packRow p)=readVars p := by
  rw [←oldVars_emit,unpackRow]

theorem packRow_letters (p : List (Symbol A ar)) : blockLetters (packRow p)=letters p := by
  rw [←blockLetters_emit,unpackRow]

end P13.MCFG.LiteralBlocks
