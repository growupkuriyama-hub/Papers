import P13.SparseAuxiliaryIndex

/-! The charged auxiliary labels are linear in the original number
of literal letters, not in the number of parses or distinct types. -/
namespace P13.MCFG.LiteralBlocks
open P11.FixedTyping

variable {A : Type*} {r d : ℕ} {ar : Fin r→ℕ}

theorem blockWords_weight (p : List (PackedSymbol A ar)) :
    ((blockWords p).map (fun w => w.val.length)).sum=blockLetters p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | inl w =>
      change w.val.length+((blockWords p).map (fun w => w.val.length)).sum=w.val.length+blockLetters p
      rw [ih]
    | inr v =>
      change ((blockWords p).map (fun w => w.val.length)).sum=0+blockLetters p
      rw [ih,Nat.zero_add]

private theorem letters_append' (p q : List (Symbol A ar)) : letters (p++q)=letters p+letters q := by
  induction p with
  | nil => simp [letters]
  | cons z p ih => cases z <;> simp only [List.cons_append,letters,ih,Nat.add_assoc]

theorem blockWeight_flat (rows : List (List (Symbol A ar))) :
    ((allBlockWords (rows.map packRow)).map (fun w => w.val.length)).sum=letters rows.flatten := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.map_cons,List.flatten_cons,letters_append']
    change (((blockWords (packRow row))++allBlockWords (rows.map packRow)).map
      (fun w => w.val.length)).sum=_
    rw [List.map_append,List.sum_append,ih,blockWords_weight,packRow_letters]

theorem lettersList_weight (p : Rule A d ar) :
    ((lettersList p).map (fun w => w.val.length)).sum=letters (List.ofFn p.body).flatten := by
  simpa only [lettersList,packed,List.map_ofFn,Function.comp_def] using blockWeight_flat (List.ofFn p.body)

theorem lettersList_count_le (p : Rule A d ar) :
    (lettersList p).length≤letters (List.ofFn p.body).flatten := by
  rw [←lettersList_weight]
  have positive (s : List (PosWord A)) : s.length≤(s.map (fun w => w.val.length)).sum := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      have hp := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact positive _

end P13.MCFG.LiteralBlocks

namespace P13.MCFG.SparseConversion
open P11.FixedTyping P13.Lower P13.MCFG.LiteralBlocks P13.MCFG.FanOne
open P13.MCFG.TupleLearning.NativeLearner

variable {A : Type*} {N : Type} (G : CountedMCFG A N)

theorem block_size_total (q : OldRule G) :
    (∑ j : BlockId G q, size G q j)≤2*letters (List.ofFn q.val.2.template.body).flatten := by
  have he : (∑ j : BlockId G q, (blockWord G q j).val.length) =
      letters (List.ofFn q.val.2.template.body).flatten := by
    rw [←List.sum_ofFn]
    change (List.ofFn (fun j : Fin (lettersList q.val.2.template).length =>
      ((lettersList q.val.2.template)[j.val]).val.length)).sum=_
    exact (congrArg List.sum (List.ofFn_getElem_eq_map (lettersList q.val.2.template)
      (fun w : PosWord A => w.val.length))).trans (lettersList_weight _)
  calc
    _ ≤ ∑ j : BlockId G q, 2*(blockWord G q j).val.length :=
      Finset.sum_le_sum (fun j _ => (BlockProgram.make_cost _).trans_le (Nat.sub_le ..))
    _ = _ := by rw [←Finset.mul_sum,he]

theorem aux_count_le_rules :
    Fintype.card (Aux G)≤2*(∑ q∈G.ruleTable,ruleCost q) := by
  classical
  refine (aux_card G).trans ?_
  calc
    _ ≤ ∑ q : OldRule G, 2*ruleCost q.val := by
      apply Finset.sum_le_sum
      intro q _
      exact (block_size_total G q).trans (Nat.mul_le_mul_left 2 (by unfold ruleCost; omega))
    _ = _ := by
      rw [←Finset.mul_sum,Finset.univ_eq_attach,Finset.sum_attach]

end P13.MCFG.SparseConversion
