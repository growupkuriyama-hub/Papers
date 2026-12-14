import P13.BooleanTypingProduct
import Mathlib.Data.List.Sort

/-! An epsilon-free exponent counter for a fixed bounded product.
Every edge consumes one letter; a block index is emitted exactly at
the last edge of that block. Equal literal letters do not merge
edges with different emissions. -/
namespace P13.BooleanComparison

open P11.FixedTyping

variable {A : Type*} {n : ℕ} (u : Fin n→PosWord A)

def word (j : Fin n) : List A := (u j).val.toList

theorem word_ne_nil (j : Fin n) : word u j≠[] := by
  intro h
  exact (u j).property ((FreeMonoid.ofList_toList _).symm.trans
    (congrArg FreeMonoid.ofList h))

theorem word_pos (j : Fin n) : 0<(word u j).length :=
  Nat.pos_of_ne_zero (List.length_eq_zero_iff.not.mpr (word_ne_nil u j))

inductive BlockState where
  | boundary : Fin (n+1) → BlockState
  | inside (j : Fin n) (i : Fin (word u j).length) (positive : Nat.lt 0 i.val) : BlockState

inductive BlockStep : BlockState u→A→Option (Fin n)→BlockState u→Prop
  | one (b : Fin (n+1)) (j : Fin n) (hb : b.val≤j.val) (h : (word u j).length=1) :
      BlockStep (.boundary b) ((word u j)[0]'(word_pos u j)) (some j) (.boundary j.castSucc)
  | enter (b : Fin (n+1)) (j : Fin n) (hb : b.val≤j.val) (h : 1<(word u j).length) :
      BlockStep (.boundary b) ((word u j)[0]'(word_pos u j)) none (.inside j ⟨1,h⟩ Nat.one_pos)
  | finish (j : Fin n) (i : Fin (word u j).length) (hp : Nat.lt 0 i.val) (hn : i.val+1=(word u j).length) :
      BlockStep (.inside j i hp) ((word u j)[i.val]) (some j) (.boundary j.castSucc)
  | advance (j : Fin n) (i : Fin (word u j).length) (hp : Nat.lt 0 i.val) (hn : i.val+1<(word u j).length) :
      BlockStep (.inside j i hp) ((word u j)[i.val]) none (.inside j ⟨i.val+1,hn⟩ (Nat.succ_pos _))

/-- The relation carries the list of completions, not just a Boolean
acceptance bit, so alternative segmentations remain visible. -/
inductive BlockRun : BlockState u→List A→List (Fin n)→BlockState u→Prop
  | nil (q : BlockState u) : BlockRun q [] [] q
  | cons {p q r : BlockState u} {a : A} {e : Option (Fin n)} {w : List A} {xs : List (Fin n)} :
      BlockStep u p a e q → BlockRun q w xs r → BlockRun p (a::w) (e.toList++xs) r

def catBlocks (idx : List (Fin n)) : List A := idx.flatMap (word u)

inductive SortedFrom : ℕ→List (Fin n)→Prop
  | nil (b : ℕ) : SortedFrom b []
  | cons {b : ℕ} {j : Fin n} {js : List (Fin n)} : b≤j.val→SortedFrom j.val js→SortedFrom b (j::js)

def Meaning (q : BlockState u) (w : List A) (idx : List (Fin n)) : Prop :=
  match q with
  | .boundary b => SortedFrom b.val idx ∧ w=catBlocks u idx
  | .inside j i _ =>
    ∃ tail, idx=j::tail ∧ SortedFrom j.val tail ∧ w=(word u j).drop i.val++catBlocks u tail

private theorem whole_block_one (j : Fin n) (h : (word u j).length=1) :
    [(word u j)[0]'(word_pos u j)]=word u j := by
  have he := List.drop_eq_getElem_cons (word_pos u j)
  rw [List.drop_zero,List.drop_eq_nil_of_le h.le] at he
  exact he.symm

theorem blockRun_meaning {q : BlockState u} {w : List A} {idx : List (Fin n)} {b : Fin (n+1)}
    (p : BlockRun u q w idx (.boundary b)) :
    Meaning u q w idx := by
  generalize hEnd : BlockState.boundary (u:=u) b = e at p
  induction p with
  | nil q =>
    subst q
    exact ⟨.nil _,rfl⟩
  | @cons p q e a emission w xs step _ ih =>
    have hi := ih hEnd
    cases step with
    | one b j hj h =>
      obtain ⟨hS,rfl⟩ := hi
      change SortedFrom b.val (j::xs) ∧
        (word u j)[0]'(word_pos u j)::catBlocks u xs=catBlocks u (j::xs)
      refine ⟨.cons hj hS,?_⟩
      change [(word u j)[0]'(word_pos u j)]++catBlocks u xs=word u j++catBlocks u xs
      rw [whole_block_one u j h]
    | enter b j hj h =>
      obtain ⟨tail,rfl,hSort,rfl⟩ := hi
      refine ⟨.cons hj hSort,?_⟩
      have he := List.drop_eq_getElem_cons (word_pos u j)
      rw [List.drop_zero] at he
      change ((word u j)[0]'(word_pos u j)::(word u j).drop 1)++catBlocks u tail=
        word u j++catBlocks u tail
      rw [←he]
    | finish j i hp hn =>
      obtain ⟨hSort,rfl⟩ := hi
      refine ⟨xs,rfl,hSort,?_⟩
      rw [List.drop_eq_getElem_cons i.isLt,List.drop_eq_nil_of_le hn.ge]
      rfl
    | advance j i hp hn =>
      obtain ⟨tail,rfl,hSort,rfl⟩ := hi
      refine ⟨tail,rfl,hSort,?_⟩
      rw [List.drop_eq_getElem_cons i.isLt]
      rfl

theorem BlockRun.append {p q r : BlockState u} {a b : List A} {x y : List (Fin n)}
    (ha : BlockRun u p a x q) (hb : BlockRun u q b y r) :
    BlockRun u p (a++b) (x++y) r := by
  induction ha with
  | nil _ => exact hb
  | cons e ht ih =>
    simp only [List.cons_append,List.append_assoc]
    exact BlockRun.cons e (ih hb)

theorem inside_block (j : Fin n) (i : Fin (word u j).length) (hp : Nat.lt 0 i.val) :
    BlockRun u (.inside j i hp) ((word u j).drop i.val) [j] (.boundary j.castSucc) := by
  have aux (fuel : ℕ) :
      ∀ (i : Fin (word u j).length) (hp : Nat.lt 0 i.val), (word u j).length-i.val=fuel →
        BlockRun u (.inside j i hp) ((word u j).drop i.val) [j] (.boundary j.castSucc) := by
    induction fuel using Nat.strong_induction_on with
    | h fuel ih =>
      intro i hp hf
      rw [List.drop_eq_getElem_cons i.isLt]
      by_cases hEnd : i.val+1=(word u j).length
      · rw [List.drop_eq_nil_of_le hEnd.ge]
        exact BlockRun.cons (BlockStep.finish j i hp hEnd) (.nil _)
      · have hn : i.val+1<(word u j).length := by have := i.isLt; omega
        have hF : (word u j).length-(i.val+1)<fuel := by omega
        exact BlockRun.cons (BlockStep.advance j i hp hn) (ih _ hF ⟨i.val+1,hn⟩ (Nat.succ_pos _) rfl)
  exact aux _ i hp rfl

theorem single_block (b : Fin (n+1)) (j : Fin n) (hb : b.val≤j.val) :
    BlockRun u (.boundary b) (word u j) [j] (.boundary j.castSucc) := by
  by_cases h : (word u j).length=1
  · rw [←whole_block_one u j h]
    exact BlockRun.cons (BlockStep.one b j hb h) (.nil _)
  · have hn : 1<(word u j).length := by have := word_pos u j; omega
    have he := List.drop_eq_getElem_cons (word_pos u j)
    rw [List.drop_zero] at he
    rw [he]
    exact BlockRun.cons (BlockStep.enter b j hb hn) (inside_block u j ⟨1,hn⟩ Nat.one_pos)

theorem sorted_blocks_run (b : Fin (n+1)) {idx : List (Fin n)} (h : SortedFrom b.val idx) :
    ∃ last : Fin (n+1), BlockRun u (.boundary b) (catBlocks u idx) idx (.boundary last) := by
  generalize hB : b.val = k at h
  induction h generalizing b with
  | nil k => exact ⟨b,.nil _⟩
  | @cons k j js hj hs ih =>
    obtain ⟨last,ht⟩ := ih j.castSucc rfl
    exact ⟨last,BlockRun.append u (single_block u b j (hB ▸ hj)) ht⟩

theorem block_runs_exact (b : Fin (n+1)) (w : List A) (idx : List (Fin n)) :
    (∃ last, BlockRun u (.boundary b) w idx (.boundary last)) ↔
      SortedFrom b.val idx ∧ w=catBlocks u idx := by
  constructor
  · rintro ⟨_,p⟩
    exact blockRun_meaning u p
  · rintro ⟨hs,rfl⟩
    exact sorted_blocks_run u b hs


end P13.BooleanComparison
