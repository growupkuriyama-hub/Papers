import P13.SparseSlotOrder

/-! Assemble the augmented slots across all rows. The global block
reader matches the concatenation of block lists, yet decoding stays
rowwise, so an old row boundary never becomes an adjacency. -/
namespace P13.MCFG.LiteralBlocks
open P11.FixedTyping

variable {A : Type*} {r k : ℕ} {ar : Fin r→ℕ}

theorem taggedRows_decode (block : ℕ→Word A) (start : ℕ)
    (rows : List (List (PackedSymbol A ar)))
    (h : ∀ j : Fin (allBlockWords rows).length,
      block (start+j.val)=((allBlockWords rows)[j.val]).val) :
    (taggedRows start rows).map (readTagged block) = rows.map (fun p => p.flatMap emit) := by
  induction rows generalizing start with
  | nil => rfl
  | cons p rows ih =>
    have hHead : ∀ j : Fin (blockWords p).length, block (start+j.val)=((blockWords p)[j.val]).val := by
      intro j
      let i : Fin (allBlockWords (p::rows)).length :=
        ⟨j.val,by simpa only [allBlockWords,List.flatMap_cons,List.length_append] using
          j.isLt.trans_le (Nat.le_add_right (blockWords p).length (allBlockWords rows).length)⟩
      have hi := h i
      change block (start+j.val)=((blockWords p++allBlockWords rows)[j.val]).val at hi
      rwa [List.getElem_append_left j.isLt] at hi
    have hTail : ∀ j : Fin (allBlockWords rows).length,
        block (start+(blockWords p).length+j.val)=((allBlockWords rows)[j.val]).val := by
      intro j
      let i : Fin (allBlockWords (p::rows)).length :=
        ⟨(blockWords p).length+j.val,by
          change (blockWords p).length+j.val<((blockWords p)++allBlockWords rows).length
          rw [List.length_append]
          omega⟩
      have hi := h i
      change block (start+((blockWords p).length+j.val)) =
        ((blockWords p++allBlockWords rows)[(blockWords p).length+j.val]).val at hi
      rw [List.getElem_append_right (Nat.le_add_right ..)] at hi
      simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using hi
    simp only [taggedRows,List.map_cons,readTagged_tag _ _ _ hHead,ih _ hTail]

theorem taggedRows_positive (start : ℕ) (rows : List (List (PackedSymbol A ar)))
    (hP : ∀ p∈rows,p≠[]) : ∀ t∈taggedRows start rows,t≠[] := by
  intro t ht
  induction rows generalizing start with
  | nil => contradiction
  | cons p rows ih =>
    rcases List.mem_cons.mp ht with rfl|hm
    · exact tag_ne_nil _ (hP p (List.mem_cons_self ..))
    · exact ih _ (fun p hp => hP p (List.mem_cons_of_mem _ hp)) hm

theorem taggedRows_fit (rows : List (List (PackedSymbol A ar))) :
    ∀ z∈(taggedRows 0 rows).flatten, fitsTag (allBlockWords rows).length z := by
  intro z hz
  cases z with
  | inr _ => trivial
  | inl n =>
    have hId : n∈blockIds (taggedRows 0 rows).flatten := List.mem_filterMap.mpr ⟨_,hz,rfl⟩
    rw [taggedRows_blockIds,List.mem_range'_1] at hId
    simpa only [fitsTag,Sum.elim_inl,Nat.zero_add] using hId.2

def expandRows (k : ℕ) (rows : List (List (Tag ar)))
    (h : ∀ z∈rows.flatten,fitsTag k z) : List (List (Symbol A (augmented ar k))) :=
  rows.pmap (fun t ht => expandTag k t ht)
    (fun t ht z hz => h z (List.mem_flatten.mpr ⟨t,ht,hz⟩))

theorem expandRows_length (k : ℕ) (rows : List (List (Tag ar)))
    (h : ∀ z∈rows.flatten,fitsTag k z) :
    (expandRows (A:=A) k rows h).length=rows.length := List.length_pmap ..

theorem expandRows_flatten (k : ℕ) (rows : List (List (Tag ar)))
    (h : ∀ z∈rows.flatten,fitsTag k z) :
    (expandRows (A:=A) k rows h).flatten=expandTag k rows.flatten h := by
  induction rows with
  | nil => rfl
  | cons t rows ih =>
    have hT : ∀ z∈t, fitsTag k z := fun z hz => h z (List.mem_append_left _ hz)
    have hRest : ∀ z∈rows.flatten,fitsTag k z := fun z hz => h z (List.mem_append_right _ hz)
    change expandTag (A:=A) k t hT++(expandRows (A:=A) k rows hRest).flatten =
      expandTag k (t++rows.flatten) h
    rw [ih hRest]
    unfold expandTag
    rw [List.pmap_append]

theorem expandRows_get (k : ℕ) (rows : List (List (Tag ar)))
    (h : ∀ z∈rows.flatten,fitsTag k z) {i : ℕ}
    (hi : i<(expandRows (A:=A) k rows h).length) :
    (expandRows (A:=A) k rows h)[i]=expandTag k (rows[i]'(by rwa [expandRows_length] at hi))
      (fun z hz => h z (List.mem_flatten.mpr ⟨_,List.getElem_mem _,hz⟩)) := by
  simp only [expandRows,List.getElem_pmap]

private theorem vars_add (x y : List (Symbol A ar)) : readVars (x++y)=readVars x++readVars y := by
  induction x with
  | nil => rfl
  | cons z x ih => cases z <;> simp only [List.cons_append,readVars,ih]

theorem vars_flatten (rows : List (List (Symbol A ar))) :
    readVars rows.flatten=rows.flatMap readVars := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp only [List.flatten_cons,List.flatMap_cons,vars_add,ih]

theorem taggedRows_rule_vars {d : ℕ} (p : Rule A d ar) :
    taggedVars (taggedRows 0 (List.ofFn fun i => packRow (p.body i))).flatten=
      readVars (List.ofFn p.body).flatten := by
  rw [taggedRows_oldVars,vars_flatten]
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,packRow_vars]

end P13.MCFG.LiteralBlocks
