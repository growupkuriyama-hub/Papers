import P13.NativeReducedInventory

/-! Quantitative counts for the complete finite tested-rule catalogue,
including the ranks and sort vectors. Counts do not charge arithmetic,
string operations, or deduplication. -/
set_option maxHeartbeats 2500000

namespace P13.MCFG.TupleLearning.Candidates
open P11.FixedTyping

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}

local instance catalogueSizeWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

local instance countPositiveWordEq : DecidableEq (PosWord A) :=
  inferInstanceAs (DecidableEq {w : Word A // w≠1})
local instance countRuleEq {n d : ℕ} {arity : Fin n→ℕ} : DecidableEq (Rule A d arity) :=
  ruleDecidableEq
local instance countRuleNamesEq {r : ℕ} {src : Fin r→Fin f} {dst : Fin f} :
    DecidableEq (RuleNames (A:=A) (src:=src) (dst:=dst)) :=
  inferInstanceAs (DecidableEq (Objects A f dst × ((i : Fin r)→Objects A f (src i))))
local instance countOperationEq {r : ℕ} {src : Fin r→Fin f} {dst : Fin f} :
    DecidableEq (Operation A r src dst) :=
  inferInstanceAs (DecidableEq {p : Rule A (dst.val+1) (fun j => (src j).val+1) //
    p.Ordered ∧ p.NonAdjacent})
local instance countCaseEq : DecidableEq (Case A f) :=
  inferInstanceAs (DecidableEq ((r : ℕ) × (src : Fin r→Fin f) × (dst : Fin f) ×
    (Operation A r src dst × RuleNames (A:=A) (src:=src) (dst:=dst))))

variable (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A) (K : Finset (Word A))

theorem oneCase_count {r : ℕ} {src : Fin r→Fin f} {dst : Fin f}
    (rows : Fin (dst.val+1)→List (Symbol A (fun j => (src j).val+1))) :
    (oneCase B s c K rows).card≤(B.card+1)^(f*(r+1)) := by
  unfold oneCase
  split
  · simp
  · rename_i p hp
    exact (le_trans (@Finset.card_image_le _ _ _ _ _) (names_count B s c K p))

theorem oneSort_count (M : RowSource A f) (r : ℕ) (src : Fin r→Fin f) (dst : Fin f) :
    (oneSort B s c K M r src dst).card≤(M r src dst).card*(B.card+1)^(f*(r+1)) := by
  unfold oneSort
  calc
    _ ≤ ∑ rows ∈ M r src dst, (oneCase B s c K rows).card := @Finset.card_biUnion_le _ _ _ _ _
    _ ≤ ∑ _rows ∈ M r src dst, (B.card+1)^(f*(r+1)) :=
      Finset.sum_le_sum (fun rows _ => oneCase_count B s c K rows)
    _ = _ := by simp

theorem oneRank_count (M : RowSource A f) (r Q : ℕ)
    (hM : ∀ src dst, (M r src dst).card≤Q) :
    (oneRank B s c K M r).card≤f^(r+1)*Q*(B.card+1)^(f*(r+1)) := by
  unfold oneRank
  calc
    _ ≤ ∑ p : (Fin r→Fin f)×Fin f, (oneSort B s c K M r p.1 p.2).card := @Finset.card_biUnion_le _ _ _ _ _
    _ ≤ ∑ _ : (Fin r→Fin f)×Fin f, Q*(B.card+1)^(f*(r+1)) :=
      Finset.sum_le_sum (fun p _ => (oneSort_count B s c K M r p.1 p.2).trans
        (Nat.mul_le_mul_right _ (hM p.1 p.2)))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        smul_eq_mul,pow_succ,Nat.mul_assoc]

theorem catalogue_count (M : RowSource A f) (R Q : ℕ)
    (hM : ∀ r≤R, ∀ src dst, (M r src dst).card≤Q) :
    (catalogue B s c K M R).card≤(R+1)*(max 1 f)^(R+1)*Q*(B.card+1)^(f*(R+1)) := by
  unfold catalogue
  calc
    _ ≤ ∑ r ∈ Finset.range (R+1), (oneRank B s c K M r).card := @Finset.card_biUnion_le _ _ _ _ _
    _ ≤ ∑ _r ∈ Finset.range (R+1), (max 1 f)^(R+1)*Q*(B.card+1)^(f*(R+1)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hR : r≤R := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      refine (oneRank_count B s c K M r Q (hM r hR)).trans (Nat.mul_le_mul ?_ ?_)
      · apply Nat.mul_le_mul_right
        refine (Nat.pow_le_pow_left (le_max_right 1 f) _).trans (Nat.pow_le_pow_right
          (by omega) (Nat.add_le_add_right hR 1))
      · exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ (Nat.add_le_add_right hR 1))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Nat.mul_assoc]

end P13.MCFG.TupleLearning.Candidates

namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}
local instance catalogueCountWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

theorem compiled_count (B : Finset (Word A)) (s : PosWord A →ₙ* S) (c : Word A→Word A)
    (K : Finset (Word A)) (hf : 0<f) (M : RowSource A f) (R : ℕ) :
    (compiled B s c K hf M R).ruleTable.card≤(catalogue B s c K M R).card+K.card+B.card := by
  have hT : (testedTable B s c K M R).card≤(catalogue B s c K M R).card := by
    unfold testedTable
    exact Finset.card_image_le.trans_eq Finset.card_attach
  have hD : (dataTable B (f:=f) K).card≤K.card := by
    unfold dataTable
    exact Finset.card_image_le.trans (Finset.card_attach.le.trans (Finset.card_filter_le ..))
  have hS : (startTable B c K hf).card≤B.card := by
    unfold startTable
    refine Finset.card_image_le.trans (Finset.card_attach.le.trans
      ((Finset.card_filter_le ..).trans ((tuple_count B 1).trans_eq ?_)))
    rw [pow_one]
  change (compiledTable B s c K hf M R).card≤_
  unfold compiledTable
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hD)) hS)

theorem label_count (B : Finset (Word A)) :
    @Fintype.card (Label B f) (labelFintype B)≤1+f*(B.card+1)^f := by
  classical
  letI := labelFintype (f:=f) B
  change Fintype.card (Label B f)≤_
  rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin f, (B.card+1)^f := by
      apply Finset.sum_le_sum
      intro i _
      change Fintype.card {x : Objects A f i // x∈tuples B (i.val+1)}≤_
      rw [Fintype.card_coe]
      exact (tuple_count B _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) i.isLt))
    _ = _ := by simp

end P13.MCFG.TupleLearning.NativeLearner
