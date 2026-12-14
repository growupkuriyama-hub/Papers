import P13.NativeCatalogueSize

/-! Concrete polynomial counts before metering implementation work.
The ordinary candidate domain is polynomial in the actual prefix
cost and the reduced row source is constant at a fixed cap. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f : ℕ}
local instance cappedCostWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def dataMass (K : Finset (Word A)) : ℕ := ∑ w∈K,(w.length+1)

omit [DecidableEq A] in
theorem data_card_mass (K : Finset (Word A)) : K.card≤dataMass K := by
  calc
    K.card=∑ _w∈K,(1:ℕ) := by simp
    _≤_ := Finset.sum_le_sum (fun _ _ => by omega)


omit [DecidableEq A] in
theorem max_length_mass (K : Finset (Word A)) : maximumLength K≤dataMass K := by
  apply Finset.sup_le
  intro w hw
  exact (Nat.le_add_right _ _).trans
    (Finset.single_le_sum (f:=fun (w : Word A) => w.length+1) (fun _ _ => Nat.zero_le _) hw)

theorem pool_count_mass (K : Finset (Word A)) :
    (pool K).card≤(dataMass K+1)^3 := by
  have hu := pool_count K (fun _ => maximumLength_spec)
  refine hu.trans ?_
  rw [show 3=1+2 by decide,pow_add,pow_one]
  exact Nat.mul_le_mul ((data_card_mass K).trans (Nat.le_succ _))
    (Nat.pow_le_pow_left (Nat.add_le_add_right (max_length_mass K) 1) _)

def ordinaryRowBudget (f R B : ℕ) : ℕ :=
  let L := 1+2*(f*R+f)
  ((L+1)*(B+f*R+1)^L)^f

theorem constraints_sum {r : ℕ} (src : Fin r→Fin f) :
    (∑ i : Fin r, ((src i).val+1))≤f*r := by
  calc
    _ ≤ ∑ _ : Fin r, f := Finset.sum_le_sum (fun i _ => (src i).isLt)
    _ = _ := by simp [Nat.mul_comm]

theorem ordinary_row_budget (K : Finset (Word A)) {r R : ℕ} (hr : r≤R)
    (src : Fin r→Fin f) (dst : Fin f) :
    (ordinarySource K r src dst).card≤ordinaryRowBudget f R (pool K).card := by
  let L := 1+2*(f*R+f)
  let l := 1+2*(f*r+f)
  have hMul := Nat.mul_le_mul_left f hr
  have hL : l≤L := by dsimp [L,l]; omega
  unfold ordinarySource
  apply (BlockTemplateSearch.rowTable_count (pool K) l).trans
  have hX := Nat.add_le_add_right (Nat.add_le_add_left ((constraints_sum src).trans hMul) (pool K).card) 1
  have hP := (Nat.pow_le_pow_left hX l).trans (Nat.pow_le_pow_right (by omega) hL)
  have hA := Nat.mul_le_mul (Nat.add_le_add_right hL 1) hP
  exact (Nat.pow_le_pow_left hA (dst.val+1)).trans (Nat.pow_le_pow_right (by positivity) dst.isLt)

variable [Fintype A]

def reducedRowBudget (f R alphabet : ℕ) : ℕ :=
  let L := max 1 (f*R)
  ((L+1)*(alphabet+f*R+1)^L)^f

theorem reduced_row_budget {r R : ℕ} (hr : r≤R) (src : Fin r→Fin f) (dst : Fin f) :
    (reducedSource (A:=A) r src dst).card≤reducedRowBudget f R (Fintype.card A) := by
  let L := max 1 (f*R)
  let l := max 1 (f*r)
  have hMul := Nat.mul_le_mul_left f hr
  have hL : l≤L := max_le (le_max_left ..) (hMul.trans (le_max_right ..))
  have hCount : Fintype.card (Symbol A (fun j => (src j).val+1))≤Fintype.card A+f*R := by
    rw [Fintype.card_sum,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Nat.add_le_add_left ((constraints_sum src).trans hMul) _
  unfold reducedSource TemplateEnumeration.goodRowTable
  refine (Finset.card_filter_le ..).trans ((Finset.card_filter_le ..).trans ?_)
  unfold TemplateEnumeration.rowTable
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  change (Fintype.card (↥(TemplateEnumeration.listsUpTo (U:=Symbol A (fun j => (src j).val+1)) l)))^(dst.val+1)≤_
  rw [Fintype.card_coe]
  refine (Nat.pow_le_pow_left (TemplateEnumeration.listsUpTo_count l) _).trans ?_
  have hBase := Nat.add_le_add_right hCount 1
  have hP := (Nat.pow_le_pow_left hBase l).trans (Nat.pow_le_pow_right (by omega) hL)
  have hA := Nat.mul_le_mul (Nat.add_le_add_right hL 1) hP
  exact (Nat.pow_le_pow_left hA (dst.val+1)).trans (Nat.pow_le_pow_right (by positivity) dst.isLt)

omit [Fintype A] in
theorem ordinary_rule_counts (hf : 0<f) (s : PosWord A →ₙ* S) (K : Finset (Word A)) (R : ℕ) :
    (ordinary hf s K R).ruleTable.card≤
      (R+1)*(max 1 f)^(R+1)*ordinaryRowBudget f R (pool K).card*((pool K).card+1)^(f*(R+1))+
        K.card+(pool K).card := by
  refine (compiled_count (pool K) s id K hf (ordinarySource K) R).trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (catalogue_count _ _ _ _ _ _ _ (fun _ hr _ _ => ordinary_row_budget K hr _ _)) _) _

variable [Fintype S]

theorem reduced_rule_counts (B : Finset (Word A)) (hf : 0<f) (s : PosWord A →ₙ* S)
    (K : Finset (Word A)) (R : ℕ) :
    (reduced B hf s K R).ruleTable.card≤
      (R+1)*(max 1 f)^(R+1)*reducedRowBudget f R (Fintype.card A)*(B.card+1)^(f*(R+1))+
        K.card+B.card := by
  refine (compiled_count B s (P13.Collect.normalize s) K hf reducedSource R).trans ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (catalogue_count _ _ _ _ _ _ _ (fun _ hr _ _ => reduced_row_budget hr _ _)) _) _

end P13.MCFG.TupleLearning.NativeLearner
