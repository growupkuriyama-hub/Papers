import P13.Stage5SharedMeter

/-! Binary size bounds through both Stage-5 charts, not bounds
on the length of the unexpanded positive witnesses themselves. -/
namespace P13.MCFG.Stage5
open P13.Lower P13.MCFG.FanOne
open P13.WeightedDerivation (liftCost)
open scoped BigOperators

variable {A N : Type*} {n : ℕ} [Fintype N] (C : CountedMCFG A N) (names : N≃Fin n)

def baseBits (g : ℕ) : ℕ := Nat.log 2 (g+1)+1
def unmarkedBits (g : ℕ) : ℕ := baseBits g*(g+1)+1
def arcBits (g : ℕ) : ℕ := baseBits g+unmarkedBits g+1
def dependencyBits (g : ℕ) : ℕ := (arcBits g+1)*(g+1)+1

theorem base_bits_fit (g : ℕ) : g+1≤2^baseBits g :=
  (Nat.lt_pow_succ_log_self (by decide : 1<2) (g+1)).le

theorem unmarked_chart_cell_bits (h : ℕ) (hh : h≤n) (q : Fin n) (v : ℕ)
    (hv : (WeightedDerivation.solve (plainRules C names) h).get q=liftCost v) :
    v<2^unmarkedBits C.g := by
  apply (WeightedDerivation.cell_bits _ _ _ _ hv (plain_limits C names) (base_bits_fit C.g)).trans_le
  unfold unmarkedBits
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hh.trans (number_names_le C names)))) _)

theorem computed_minimum_bits (X : N) :
    minimumAt names (unmarkedMinima C names) X<2^unmarkedBits C.g := by
  unfold minimumAt
  cases he : (unmarkedMinima C names).get (names X) with
  | top => exact Nat.two_pow_pos _
  | coe v => exact unmarked_chart_cell_bits C names n le_rfl (names X) v he

theorem computed_excess_bits (r : RuleId C.grammar) (hr : r∈C.ruleTable) :
    computedDebit C names (unmarkedMinima C names) r≤2^arcBits C.g := by
  let B := 2^unmarkedBits C.g
  have hL : letters (List.ofFn r.2.template.body).flatten≤C.g := by
    have he : letters (List.ofFn r.2.template.body).flatten≤ruleCost r := by unfold ruleCost; omega
    exact he.trans (shape_count_le C r hr)
  have hR := C.rank_le r.1 r.2 ((C.exactRules r).mp hr)
  have hChildren : (List.ofFn (fun i : Fin r.2.rank =>
      minimumAt names (unmarkedMinima C names) (r.2.child i))).sum≤C.g*B := by
    rw [List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin r.2.rank,B := Finset.sum_le_sum fun i _ => (computed_minimum_bits C names (r.2.child i)).le
      _ = r.2.rank*B := by simp
      _ ≤ C.g*B := Nat.mul_le_mul_right _ hR
  calc
    _ ≤ computedRuleWeight C names (unmarkedMinima C names) r := Nat.sub_le _ _
    _ ≤ C.g+C.g*B := Nat.add_le_add hL hChildren
    _ = C.g*(1+B) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ (2^baseBits C.g)*(2^unmarkedBits C.g*2) := Nat.mul_le_mul
      (C.g.le_succ.trans (base_bits_fit C.g)) (by have hPos : 0<B := Nat.two_pow_pos _; change 1+B≤B*2; omega)
    _ = (2:ℕ)^arcBits C.g := by rw [arcBits,pow_succ,pow_add,Nat.mul_assoc]

theorem dependency_limits (r : WeightedDerivation.Rule (Fin n))
    (hr : r∈dependencyTable C names (unmarkedMinima C names)) :
    r.literalCost≤2^arcBits C.g ∧ r.child.length≤2^arcBits C.g := by
  have hAr := (dependency_arity C names _ _ hr).trans (Nat.one_le_pow (arcBits C.g) 2 (by decide))
  refine ⟨?_,hAr⟩
  rcases (dependencyTable_exact C names _ _).mp hr with rfl|⟨q,hq,j,rfl⟩
  · exact Nat.zero_le _
  · exact computed_excess_bits C names q hq

theorem dependency_chart_cell_bits (h : ℕ) (hh : h≤n) (q : Fin n) (v : ℕ)
    (hv : (WeightedDerivation.solve (dependencyTable C names (unmarkedMinima C names)) h).get q=liftCost v) :
    v<2^dependencyBits C.g := by
  have hBase : 2^arcBits C.g+1≤2^(arcBits C.g+1) := by
    rw [pow_succ]
    have hz : 0<(2:ℕ)^arcBits C.g := Nat.two_pow_pos _
    omega
  apply (WeightedDerivation.cell_bits _ _ _ _ hv (dependency_limits C names) hBase).trans_le
  unfold dependencyBits
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hh.trans (number_names_le C names)))) _)


def markedBits (g : ℕ) : ℕ := max (max (unmarkedBits g) (arcBits g)) (dependencyBits g)+2

theorem marked_lookup_bits (P : ShortPlan C.grammar) (r : RuleId C.grammar)
    (hr : r∈C.ruleTable) (v : ℕ)
    (hv : batchCost C names (batchCharts C names) r=liftCost v) : v<2^markedBits C.g := by
  let b := max (max (unmarkedBits C.g) (arcBits C.g)) (dependencyBits C.g)
  let d := (dependencyDistances C names).get (names r.1)
  change (unmarkedMinima C names).get (names C.start)+d+
    liftCost (computedDebit C names (unmarkedMinima C names) r)=liftCost v at hv
  cases hd : d with
  | top => simp [hd,liftCost] at hv
  | coe k =>
    have hk : (dependencyDistances C names).get (names r.1)=liftCost k := hd
    have hD := dependency_chart_cell_bits C names n le_rfl _ _ hk
    have hU := computed_minimum_bits C names C.start
    have hE := computed_excess_bits C names r hr
    have hU' : minimumAt names (unmarkedMinima C names) C.start≤2^b :=
      hU.le.trans (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans (le_max_left _ _)))
    have hE' : computedDebit C names (unmarkedMinima C names) r≤2^b :=
      hE.trans (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans (le_max_left _ _)))
    have hD' : k≤2^b := hD.le.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    rw [unmarked_minima_exact C names P,←computed_minimum_eq C names P,hd] at hv
    have hadd (a c : ℕ) : liftCost (a+c)=liftCost a+liftCost c := map_add WithTop.addHom _ _
    change liftCost _+liftCost k+liftCost _=liftCost v at hv
    rw [←hadd,←hadd] at hv
    have he : minimumAt names (unmarkedMinima C names) C.start+k+
        computedDebit C names (unmarkedMinima C names) r=v := WithTop.coe_injective hv
    change v<2^(b+2)
    rw [pow_add]
    have hp : 0<(2:ℕ)^b := Nat.two_pow_pos _
    change v<2^b*4
    omega

end P13.MCFG.Stage5
