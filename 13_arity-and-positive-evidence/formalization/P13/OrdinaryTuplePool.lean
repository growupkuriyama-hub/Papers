import P13.BlockTemplateSearch
import P13.TupleRuleTests

/-! The ordinary operator draws all tested words, component nodes,
and literal grammar blocks from actual substrings of its data. This
makes the finite test inventories complete without inspecting a
target parse or enumerating all short strings. -/
namespace P13.MCFG.TupleLearning.Candidates
open P11.FixedTyping P13.TupleContext P13.MCFG.Substring

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def pool (K : Finset (Word A)) : Finset (Word A) := K.biUnion Substring.words

theorem pool_exact {K : Finset (Word A)} {u : Word A} :
    u∈pool K ↔ ∃ w∈K, Factor u w := by
  rw [pool,Finset.mem_biUnion]
  exact exists_congr (fun w => and_congr_right' Substring.words_exact)

theorem pool_count (K : Finset (Word A)) {l : ℕ} (h : ∀ w∈K,w.length≤l) :
    (pool K).card≤K.card*(l+1)^2 := by
  unfold pool
  calc
    _ ≤ ∑ w∈K,(Substring.words w).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ K,(l+1)^2 := Finset.sum_le_sum (fun w hw =>
      (Substring.words_card w).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (h w hw) 1) 2))
    _ = _ := by simp

omit [DecidableEq A] in
private theorem factor_in_prod {ls : List (Word A)} {w : Word A} (h : w∈ls) :
    Factor w ls.prod := by
  induction ls with
  | nil => contradiction
  | cons z ls ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨1,ls.prod,by simp⟩
    · exact (ih h).trans ⟨z,1,by simp⟩

omit [DecidableEq A] in
private theorem endpoints_factor {d : ℕ} (E : TupleContext A d) (x : Tuple A d) :
    Factor E.left (E.fill x) ∧ Factor E.right (E.fill x) := by
  let v := (List.ofFn fun i => (x i).val*E.afterHole i).prod
  change Factor E.left (E.left*v*E.right) ∧ Factor E.right (E.left*v*E.right)
  exact ⟨⟨1,v*E.right,by simp [mul_assoc]⟩,⟨E.left*v,1,by simp only [mul_one]⟩⟩

omit [DecidableEq A] in
private theorem slot_gap_factor {d : ℕ} (E : TupleContext A d) (x : Tuple A d) (i : Fin d) :
    Factor ((x i).val*E.afterHole i) (E.fill x) := by
  let v := (List.ofFn fun i => (x i).val*E.afterHole i)
  exact (factor_in_prod (List.mem_ofFn.mpr ⟨i,rfl⟩ : (x i).val*E.afterHole i∈v)).trans ⟨E.left,E.right,rfl⟩

omit [DecidableEq A] in
theorem component_factor {d : ℕ} (E : TupleContext A d) (x : Tuple A d) (i : Fin d) :
    Factor (x i).val (E.fill x) :=
  (show Factor (x i).val ((x i).val*E.afterHole i) from ⟨1,E.afterHole i,by simp only [one_mul]⟩).trans (slot_gap_factor E x i)

omit [DecidableEq A] in
theorem internal_gap_factor {d : ℕ} (E : TupleContext A d) (x : Tuple A d) (i : Fin (d-1)) :
    Factor (E.gaps i).val (E.fill x) := by
  let j : Fin d := ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le ..)⟩
  have hj : E.afterHole j=(E.gaps i).val := by
    unfold afterHole
    rw [dif_pos (show j.val<d-1 from i.isLt)]
  have hF : Factor (E.afterHole j) (E.fill x) :=
    (show Factor (E.afterHole j) ((x j).val*E.afterHole j) from ⟨(x j).val,1,by simp⟩).trans (slot_gap_factor E x j)
  exact hj ▸ hF

theorem all_words_in_pool {K : Finset (Word A)} {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (p : Operation A r src dst) (E : TupleContext A (dst.val+1))
    (x : Objects A f dst) (ys : ∀ j, Objects A f (src j))
    (_ : E.fill x∈K) (_ : E.fill (p.val.eval ys)∈K) :
    E.left∈pool K ∧ (∀ i, (E.gaps i).val∈pool K) ∧ E.right∈pool K ∧
      (∀ i, (x i).val∈pool K) ∧ (∀ j i, (ys j i).val∈pool K) ∧
      (∀ i w, w∈LiteralBlocks.words (LiteralBlocks.encode (p.val.body i)) → w∈pool K) := by
  rename_i hx hy
  have hEndpoints := endpoints_factor E x
  refine ⟨pool_exact.mpr ⟨_,hx,hEndpoints.1⟩,
    fun i => pool_exact.mpr ⟨_,hx,internal_gap_factor E x i⟩,
    pool_exact.mpr ⟨_,hx,hEndpoints.2⟩,fun i => pool_exact.mpr ⟨_,hx,component_factor E x i⟩,?_,?_⟩
  · intro i j
    obtain ⟨k,hF⟩ := child_component_factor p.val ys i j
    exact pool_exact.mpr ⟨_,hy,hF.trans (component_factor E (p.val.eval ys) k)⟩
  · intro i w hw
    have hF := LiteralBlocks.literal_block_factor ys (p.val.body i) w hw
    exact pool_exact.mpr ⟨_,hy,hF.trans (component_factor E (p.val.eval ys) i)⟩

theorem ordinary_pass_enumerated [Fintype A] {K : Finset (Word A)} {r : ℕ}
    {src : Fin r→Fin f} {dst : Fin f} (s : PosWord A →ₙ* S) (p : Operation A r src dst)
    (E : TupleContext A (dst.val+1)) (x : Objects A f dst)
    (ys : ∀ j, Objects A f (src j))
    (_ : type s x=type s (p.val.eval ys)) (_ : E.fill x∈K) (_ : E.fill (p.val.eval ys)∈K) :
    p.val.body∈BlockTemplateSearch.rowTable (pool K) (1+2*(f*r+f)) ∧
      (x,ys)∈namesTable (pool K) s id K p := by
  rename_i ht hx hy
  obtain ⟨hL,hG,hR,hX,hY,hB⟩ := all_words_in_pool p E x ys hx hy
  constructor
  · apply BlockTemplateSearch.rowTable_complete (pool K) _ p _ hB
    intro i
    have hAB := LiteralBlocks.entire_block_cap p.val f dst.isLt (fun j => (src j).isLt)
    have hOne := Finset.single_le_sum
      (f:=fun i => (LiteralBlocks.words (LiteralBlocks.encode (p.val.body i))).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change (LiteralBlocks.words (LiteralBlocks.encode (p.val.body i))).length ≤
      ∑ j, (LiteralBlocks.words (LiteralBlocks.encode (p.val.body j))).length at hOne
    rw [LiteralBlocks.block_count] at hOne
    have hLe := hOne.trans hAB
    omega
  · exact (names_exact (pool K) s id K p x ys).mpr ⟨hX,hY,ht,E,hL,hG,hR,hx,hy⟩

end P13.MCFG.TupleLearning.Candidates
