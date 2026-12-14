import P13.OneSidedInclusion
import P13.MarkedThicknessExact
import P13.WeightedCostBits
import P13.MeteredWeightTable

/-! Remove the supplied left thickness from the executable
one-sided comparison. The original rule, not a grammar after
normalization, is marked. An unproductive marked rule returns
infinite cost rather than pretending its minimum is zero. -/
namespace P13.MCFG.MarkedThickness

open P11.FixedTyping P13.Lower P13.MCFG.FanOne
open P13.MCFG.TupleLearning.NativeLearner

variable {A N : Type*} {n : ℕ} (G : CountedMCFG A N)
variable (e : (N×Bool) ≃ Fin n) (q : RuleId G.grammar)
variable [DecidableEq (RuleId G.grammar)]

theorem emitted_budget [Fintype N] : (table G e q).card≤2*G.g := by
  have h := table_count G e q
  apply h.trans
  calc
    _ ≤ ∑ r∈G.ruleTable,2*ruleCost r := by
      apply Finset.sum_le_sum
      intro r _
      unfold ruleCost
      omega
    _ = 2*(∑ r∈G.ruleTable,ruleCost r) := (Finset.mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans (le_max_right ..))

theorem resource_limits [Fintype N] (r : WeightedDerivation.Rule (Fin n)) (hr : r∈table G e q) :
    r.literalCost≤G.g ∧ r.child.length≤G.g := by
  obtain ⟨p,hp,m,_,rfl⟩ := (emitted_exact G e q).mp hr
  refine ⟨?_,by rw [child_len]; exact G.rank_le p.1 p.2 ((G.exactRules p).mp hp)⟩
  have hSingle := Finset.single_le_sum (f:=fun r : RuleId G.grammar => ruleCost r)
    (fun _ _ => Nat.zero_le _) hp
  have h : (record G e p m).literalCost≤ruleCost p := by
    unfold record ruleCost
    simp only
    omega
  exact (h.trans hSingle).trans ((Nat.le_add_left ..).trans (le_max_right ..))

include e in
omit [DecidableEq (RuleId G.grammar)] in
theorem round_count [Fintype N] : n≤2*G.g := by
  have h : n=Fintype.card (N×Bool) := (Fintype.card_fin n).symm.trans (Fintype.card_congr e).symm
  rw [h,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ G.card_le

theorem finite_cell_bits [Fintype N] (k : ℕ) (hk : k≤n) (x : Fin n) (v : ℕ)
    (hv : (WeightedDerivation.solve (table G e q) k).get x=WeightedDerivation.liftCost v) :
    v<2^((Nat.log 2 (G.g+1)+1)*(2*G.g+1)+1) := by
  apply (WeightedDerivation.cell_bits _ _ _ _ hv (resource_limits G e q)
    (Nat.lt_pow_succ_log_self (by decide : 1<2) (G.g+1)).le).trans_le
  exact Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hk.trans (round_count G e)) 1)) 1)

theorem marked_table_charge [Fintype N] :
    (WeightedDerivation.Meter.run (table G e q).toList n).steps ≤
      (2*G.g)+1+(2*G.g)*(1+(2*G.g)*(1+(2*G.g)*(2*G.g+4))) := by
  have h := WeightedDerivation.Meter.run_charge (table G e q).toList n G.g
    (fun r hr => (resource_limits G e q r (Finset.mem_toList.mp hr)).2)
  rw [Finset.length_toList] at h
  have hN := round_count G e
  exact h.trans (Nat.add_le_add (Nat.add_le_add_right hN 1)
    (Nat.mul_le_mul hN (Nat.add_le_add_left
      (Nat.mul_le_mul hN (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (emitted_budget G e q)) 1)) 1)))

theorem finite_of_bound {B : ℕ} (h : ThicknessLE G.grammar G.start B) :
    ∃ T : ℕ, thickness G e=WeightedDerivation.liftCost T ∧ T≤B := by
  have hT := (thickness_iff G e B).mpr h
  cases he : thickness G e with
  | top => exact (not_le_of_gt (WithTop.coe_lt_top B) (he ▸ hT)).elim
  | coe T => exact ⟨T,rfl,WithTop.coe_le_coe.mp (he ▸ hT)⟩

theorem least_of_finite {T : ℕ} (h : thickness G e=WeightedDerivation.liftCost T) :
    ThicknessLE G.grammar G.start T ∧
      ∀ U, ThicknessLE G.grammar G.start U → T≤U := by
  refine ⟨(thickness_iff G e T).mp h.le,?_⟩
  intro U hU
  have h' := (thickness_iff G e U).mpr hU
  rw [h] at h'
  exact WithTop.coe_le_coe.mp h'

end P13.MCFG.MarkedThickness

namespace P13.Comparison
open P11.FixedTyping P13.Lower P13.TupleContext P13.Completion P13.Collect
open P13.MCFG P13.MCFG.FanOne P13.MCFG.MarkedThickness P13.MCFG.TupleLearning.NativeLearner

variable {A : Type} [DecidableEq A]

def computedInclusion {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {n : ℕ}
    (G : CountedMCFG A N) (H : CountedMCFG A M) (names : (N×Bool) ≃ Fin n)
    [DecidableEq (RuleId G.grammar)] (e e' : Bool)
    (bs : List (Word A)) (Reg : RegularExpression A) (c D g : ℕ) : Option Bool :=
  WithTop.recTopCoe none
    (fun T => some (inclusionCheck G H e e' bs Reg (comparisonBound c D g (max 1 T))))
    (thickness G names)

theorem computed_inclusion_correct {S : Type*} [Fintype A] [Semigroup S] [Fintype S] [DecidableEq S]
    (s : PosWord A →ₙ* S) {f h : ℕ} (hf : 0<f) (hfh : f≤h) (hTwo : 2≤h) (onto : Function.Surjective s) :
    ∃ (Reg : RegularExpression A) (bs : List (Word A)) (c D : ℕ),
      ∀ {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {n : ℕ}
        (G : CountedMCFG A N) (H : CountedMCFG A M) (names : (N×Bool) ≃ Fin n)
        [DecidableEq (RuleId G.grammar)] (e e' : Bool) (B : ℕ),
        Admitted s G B f h → SubUpTo s (withEmpty H.lang e') h →
        (computedInclusion G H names e e' bs Reg c D G.g = some true ↔
          withEmpty G.lang e ⊆ withEmpty H.lang e') := by
  obtain ⟨Reg,bs,c,D,hCover,hBound⟩ := one_sided_semantic s hf hfh hTwo onto
  refine ⟨Reg,bs,c,D,?_⟩
  intro N M _ _ _ _ n G H names _ e e' B hA hH
  obtain ⟨T,hT,_⟩ := finite_of_bound G names hA.2.2.2.2.1
  have hThin := (least_of_finite G names hT).1
  have hNew : Admitted s G (max 1 T) f h :=
    ⟨hA.1,hA.2.1,hA.2.2.1,(Nat.zero_lt_succ 0).trans_le (le_max_left ..),
      fun X r hr => by
        obtain ⟨t,hU,hB⟩ := hThin X r hr
        exact ⟨t,hU,hB.trans (le_max_right ..)⟩,hA.2.2.2.2.2⟩
  unfold computedInclusion
  rw [hT]
  change some (inclusionCheck G H e e' bs Reg (comparisonBound c D G.g (max 1 T))) = some true ↔ _
  rw [Option.some.injEq,inclusionCheck_correct G H e e' bs Reg _ hCover]
  exact (hBound G (max 1 T) e _ hNew hH).symm

end P13.Comparison
