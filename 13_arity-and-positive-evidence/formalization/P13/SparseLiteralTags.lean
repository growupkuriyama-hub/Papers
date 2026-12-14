import P13.SparseLiteralRows

/-! Assign a new child identifier to each literal block occurrence.
Equal block words at different positions deliberately get different
children, so the transformed template remains linear. -/
namespace P13.MCFG.LiteralBlocks
open P11.FixedTyping

variable {A : Type*} {r : ℕ} {ar : Fin r→ℕ}

abbrev Tag (ar : Fin r→ℕ) := ℕ ⊕ Var ar

def blockWords (ps : List (PackedSymbol A ar)) : List (PosWord A) :=
  ps.filterMap (fun p => p.elim some (fun _ => none))

theorem blockWords_count (ps : List (PackedSymbol A ar)) : (blockWords ps).length=blockTokens ps := rfl

def tag (start : ℕ) : List (PackedSymbol A ar) → List (Tag ar)
  | [] => []
  | Sum.inl _::xs => Sum.inl start::tag (start+1) xs
  | Sum.inr v::xs => Sum.inr v::tag start xs

def blockIds (ps : List (Tag ar)) : List ℕ :=
  ps.filterMap (fun p => p.elim some (fun _ => none))

def taggedVars (ps : List (Tag ar)) : List (Var ar) :=
  ps.filterMap (fun p => p.elim (fun _ => none) some)

theorem tag_words (start : ℕ) (ps : List (PackedSymbol A ar)) :
    blockIds (tag start ps)=List.range' start (blockWords ps).length := by
  induction ps generalizing start with
  | nil => rfl
  | cons z ps ih =>
    cases z with
    | inl b =>
      change start::blockIds (tag (start+1) ps)=List.range' start ((blockWords ps).length+1)
      rw [ih,List.range'_succ]
    | inr v => exact ih start

theorem tag_vars (start : ℕ) (ps : List (PackedSymbol A ar)) :
    taggedVars (tag start ps)=oldVars ps := by
  induction ps generalizing start with
  | nil => rfl
  | cons z ps ih =>
    cases z with
    | inl b => exact ih (start+1)
    | inr v => exact congrArg (v::·) (ih start)

theorem tag_ne_nil (start : ℕ) {ps : List (PackedSymbol A ar)} (h : ps≠[]) :
    tag start ps≠[] := by
  cases ps with
  | nil => exact (h rfl).elim
  | cons z zs => cases z <;> exact List.cons_ne_nil _ _

def taggedRows (start : ℕ) : List (List (PackedSymbol A ar)) → List (List (Tag ar))
  | [] => []
  | p::ps => tag start p::taggedRows (start+(blockWords p).length) ps

def allBlockWords (ps : List (List (PackedSymbol A ar))) : List (PosWord A) :=
  ps.flatMap blockWords

theorem taggedRows_length (start : ℕ) (ps : List (List (PackedSymbol A ar))) :
    (taggedRows start ps).length=ps.length := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih => simp only [taggedRows,List.length_cons,ih]

private theorem blockIds_append (p q : List (Tag ar)) :
    blockIds (p++q)=blockIds p++blockIds q := List.filterMap_append

private theorem taggedVars_append (p q : List (Tag ar)) :
    taggedVars (p++q)=taggedVars p++taggedVars q := List.filterMap_append

theorem taggedRows_blockIds (start : ℕ) (ps : List (List (PackedSymbol A ar))) :
    blockIds (taggedRows start ps).flatten=List.range' start (allBlockWords ps).length := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    simp only [taggedRows,List.flatten_cons,blockIds_append,tag_words,ih,
      allBlockWords,List.flatMap_cons,List.length_append]
    exact List.range'_append_1

theorem taggedRows_oldVars (start : ℕ) (ps : List (List (PackedSymbol A ar))) :
    taggedVars (taggedRows start ps).flatten=(ps.flatMap oldVars) := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    simp only [taggedRows,List.flatten_cons,taggedVars_append,tag_vars,ih,List.flatMap_cons]

theorem tag_rule_blocks {d : ℕ} (p : Rule A d ar) (f : ℕ)
    (hOut : d≤f) (hIn : ∀ j, ar j≤f) :
    (allBlockWords (List.ofFn fun i => packRow (p.body i))).length≤f*r+f := by
  simpa only [allBlockWords,List.flatMap_def,List.length_flatten,
    List.map_map,List.map_ofFn,Function.comp_def,List.sum_ofFn,blockWords_count] using
    packRule_count p f hOut hIn

def readTagged (block : ℕ→Word A) (ts : List (Tag ar)) : List (Symbol A ar) :=
  ts.flatMap (fun z => z.elim (fun j => (block j).toList.map Sum.inl) (fun v => [Sum.inr v]))

theorem readTagged_tag (block : ℕ→Word A) (start : ℕ) (ps : List (PackedSymbol A ar))
    (read_correct : ∀ j : Fin (blockWords ps).length,
      block (start+j.val)=((blockWords ps)[j.val]).val) :
    readTagged block (tag start ps)=ps.flatMap emit := by
  induction ps generalizing start with
  | nil => rfl
  | cons z ps ih =>
    cases z with
    | inl w =>
      have h : block start=w.val := by
        let zero : Fin (blockWords (Sum.inl w::ps)).length :=
          ⟨0,by change 0<(blockWords ps).length+1; omega⟩
        have he := read_correct zero
        change block (start+0)=w.val at he
        simpa only [Nat.add_zero] using he
      have hTail : ∀ j : Fin (blockWords ps).length,
          block (start+1+j.val)=((blockWords ps)[j.val]).val := by
        intro j
        let jj : Fin (blockWords (Sum.inl w::ps)).length :=
          ⟨j.val+1,by change j.val+1<(blockWords ps).length+1; exact Nat.succ_lt_succ j.isLt⟩
        have he := read_correct jj
        change block (start+(j.val+1))=((blockWords ps)[j.val]).val at he
        rw [show start+1+j.val=start+(j.val+1) by omega,he]
      change (block start).toList.map Sum.inl++readTagged block (tag (start+1) ps)=_
      rw [h,ih _ hTail]
      rfl
    | inr v =>
      change Sum.inr v::readTagged block (tag start ps)=_
      rw [ih start read_correct]
      rfl

theorem readPackedRow (row : List (Symbol A ar)) (block : ℕ→Word A) (start : ℕ)
    (hRead : ∀ j : Fin (blockWords (packRow row)).length,
      block (start+j.val)=((blockWords (packRow row))[j.val]).val) :
    readTagged block (tag start (packRow row))=row :=
  (readTagged_tag block start _ hRead).trans (unpackRow row)


/-- Replacing a nonempty block by a fresh slot cannot make two old
variables become adjacent. Row boundaries are not changed. -/
theorem tag_no_new_old_adjacency (row : List (Symbol A ar)) (block : ℕ→Word A) (start : ℕ)
    (read_correct : ∀ j : Fin (blockWords (packRow row)).length,
      block (start+j.val)=((blockWords (packRow row))[j.val]).val)
    {before suffix : List (Tag ar)} {v w : Var ar}
    (h : tag start (packRow row)=before++[Sum.inr v,Sum.inr w]++suffix) :
    row=readTagged block before++[Sum.inr v,Sum.inr w]++readTagged block suffix := by
  rw [←readPackedRow row block start read_correct,h]
  simp only [readTagged,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.nil_append,
    Sum.elim_inr,List.singleton_append, List.cons_append]

theorem tag_fresh_disjoint (start : ℕ) (rows : List (List (PackedSymbol A ar))) :
    (blockIds (taggedRows start rows).flatten).Nodup := by
  rw [taggedRows_blockIds]
  exact List.nodup_range'


end P13.MCFG.LiteralBlocks
