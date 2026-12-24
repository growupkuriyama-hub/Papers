import P13.MeteredOrdinaryOperator
import P13.MeteredPrefixOperators

/-! The step count of the membership procedure for the tuple operator
is polynomial in the cost of the data and the length of the query, for
every fixed fan-out and rank cap. The count itself was checked before;
here its closed expression is bounded by c*(D+n+1)^d. -/
namespace P13.RuntimePolynomial
open P13.MCFG P13.MCFG.QueryChart P13.MCFG.MeteredCompilerRows P13.MCFG.TemplateValidation.Metered
open P13.MCFG.TupleLearning.Candidates P13.MCFG.TupleLearning.Candidates.Metered
open P13.MCFG.TupleLearning.NativeLearner.Metered

/-- Polynomially bounded functions of the data cost and query length. -/
def Pol (F : ℕ → ℕ → ℕ) : Prop := ∃ c d : ℕ, ∀ D n, F D n≤c*(D+n+1)^d

namespace Pol
variable {F G : ℕ → ℕ → ℕ}

theorem const (k : ℕ) : Pol fun _ _ => k := ⟨k,0,fun _ _ => by rw [pow_zero,Nat.mul_one]⟩

theorem data : Pol fun D _ => D := ⟨1,1,fun D n => by
  show D≤1*(D+n+1)^1
  rw [pow_one]; omega⟩

theorem query : Pol fun _ n => n := ⟨1,1,fun D n => by
  show n≤1*(D+n+1)^1
  rw [pow_one]; omega⟩

theorem add (hF : Pol F) (hG : Pol G) : Pol fun D n => F D n+G D n := by
  obtain ⟨c,d,h⟩ := hF
  obtain ⟨c',d',h'⟩ := hG
  refine ⟨c+c',d+d',fun D n => ?_⟩
  have hx : 0<D+n+1 := Nat.succ_pos _
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((h D n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.le_add_right _ _))))
    ((h' D n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.le_add_left _ _))))

theorem mul (hF : Pol F) (hG : Pol G) : Pol fun D n => F D n*G D n := by
  obtain ⟨c,d,h⟩ := hF
  obtain ⟨c',d',h'⟩ := hG
  refine ⟨c*c',d+d',fun D n => (Nat.mul_le_mul (h D n) (h' D n)).trans (le_of_eq ?_)⟩
  rw [pow_add]
  exact Nat.mul_mul_mul_comm _ _ _ _

theorem pow (hF : Pol F) (k : ℕ) : Pol fun D n => F D n^k := by
  obtain ⟨c,d,h⟩ := hF
  refine ⟨c^k,d*k,fun D n => (Nat.pow_le_pow_left (h D n) k).trans (le_of_eq ?_)⟩
  rw [mul_pow,pow_mul]

theorem sum {I : Type*} (s : Finset I) {F : I → ℕ → ℕ → ℕ} (h : ∀ i, Pol (F i)) :
    Pol fun D n => ∑ i∈s,F i D n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Pol

syntax "pol_step" : tactic
macro_rules | `(tactic| pol_step) => `(tactic| (with_reducible apply Pol.sum; intro _))
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply Pol.pow)
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply Pol.mul)
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply Pol.add)
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible exact Pol.query)
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible exact Pol.data)
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible exact Pol.const _)
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible assumption)

section Budgets
variable {a b c e g k l m u v w : ℕ → ℕ → ℕ}

theorem p_MeteredBoundedLists_debit (hb : Pol b) (i : ℕ) :
    Pol fun D n => P13.MeteredBoundedLists.debit (b D n) i := by
  dsimp only [P13.MeteredBoundedLists.debit]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_MeteredBoundedLists_debit)

theorem p_MeteredDependent_debit (hb : Pol b) (i : ℕ) :
    Pol fun D n => P13.MeteredDependent.debit (b D n) i := by
  dsimp only [P13.MeteredDependent.debit]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_MeteredDependent_debit)

theorem p_MeteredDedup_debit (ha : Pol a) (hb : Pol b) :
    Pol fun D n => P13.MeteredDedup.debit (a D n) (b D n) := by
  dsimp only [P13.MeteredDedup.debit]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_MeteredDedup_debit)

theorem p_poolPieces (hb : Pol b) :
    Pol fun D n => poolPieces (b D n) := by
  dsimp only [poolPieces]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_poolPieces)

theorem p_poolEmit (hb : Pol b) :
    Pol fun D n => poolEmit (b D n) := by
  dsimp only [poolEmit]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_poolEmit)

theorem p_poolBudget (hb : Pol b) :
    Pol fun D n => poolBudget (b D n) := by
  dsimp only [poolBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_poolBudget)

theorem p_labelCap (hb : Pol b) (i : ℕ) :
    Pol fun D n => labelCap i (b D n) := by
  dsimp only [labelCap]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_labelCap)

theorem p_labelBudget (hl : Pol l) (i : ℕ) :
    Pol fun D n => labelBudget i (l D n) := by
  dsimp only [labelBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_labelBudget)

theorem p_ruleBound (hb : Pol b) (i j : ℕ) :
    Pol fun D n => ruleBound i j (b D n) := by
  dsimp only [ruleBound]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_ruleBound)

theorem p_compilerSize (hb : Pol b) (hc : Pol c) (hv : Pol v) (i j : ℕ) :
    Pol fun D n => compilerSize i j (b D n) (c D n) (v D n) := by
  dsimp only [compilerSize]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_compilerSize)

theorem p_taggedBudget (hl : Pol l) (hg : Pol g) (i j : ℕ) :
    Pol fun D n => taggedBudget i (l D n) j (g D n) := by
  dsimp only [taggedBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_taggedBudget)

theorem p_rosterBudget (hu : Pol u) (hv : Pol v) (i : ℕ) :
    Pol fun D n => rosterBudget i (u D n) (v D n) := by
  dsimp only [rosterBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_rosterBudget)

theorem p_startsBudget (hb : Pol b) (hc : Pol c) (hw : Pol w) :
    Pol fun D n => startsBudget (b D n) (c D n) (w D n) := by
  dsimp only [startsBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_startsBudget)

theorem p_compiledRawBudget (hu : Pol u) (hv : Pol v) (hb : Pol b) (hc : Pol c) (hw : Pol w) (i : ℕ) :
    Pol fun D n => compiledRawBudget i (u D n) (v D n) (b D n) (c D n) (w D n) := by
  dsimp only [compiledRawBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_compiledRawBudget)

theorem p_packedBudget (hb : Pol b) (hc : Pol c) (hl : Pol l) (hw : Pol w) (hu : Pol u) (hv : Pol v) (i j : ℕ) :
    Pol fun D n => packedBudget i j (b D n) (c D n) (l D n) (w D n) (u D n) (v D n) := by
  dsimp only [packedBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_packedBudget)

theorem p_pieceBudget (ha : Pol a) :
    Pol fun D n => pieceBudget (a D n) := by
  dsimp only [pieceBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_pieceBudget)

theorem p_pieceInventoryBudget (ha : Pol a) :
    Pol fun D n => pieceInventoryBudget (a D n) := by
  dsimp only [pieceInventoryBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_pieceInventoryBudget)

theorem p_enumerateCost (hb : Pol b) (i j : ℕ) :
    Pol fun D n => enumerateCost (b D n) i j := by
  dsimp only [enumerateCost]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_enumerateCost)

theorem p_rosterChoices (ha : Pol a) (i j : ℕ) :
    Pol fun D n => rosterChoices (a D n) i j := by
  dsimp only [rosterChoices]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_rosterChoices)

theorem p_testCost (hg : Pol g) (ha : Pol a) (i : ℕ) :
    Pol fun D n => testCost (g D n) (a D n) i := by
  dsimp only [testCost]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_testCost)

theorem p_cacheBudget (hg : Pol g) (ha : Pol a) (i j : ℕ) :
    Pol fun D n => cacheBudget (g D n) (a D n) i j := by
  dsimp only [cacheBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_cacheBudget)

theorem p_buildRuleBudget (hg : Pol g) (ha : Pol a) (i j : ℕ) :
    Pol fun D n => buildRuleBudget (g D n) (a D n) i j := by
  dsimp only [buildRuleBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_buildRuleBudget)

theorem p_entryBudget (ha : Pol a) (i : ℕ) :
    Pol fun D n => entryBudget i (a D n) := by
  dsimp only [entryBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_entryBudget)

theorem p_paidClauseBudget (ha : Pol a) (hk : Pol k) (i j : ℕ) :
    Pol fun D n => paidClauseBudget i (a D n) j (k D n) := by
  dsimp only [paidClauseBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_paidClauseBudget)

theorem p_paidMaterializeBudget (hg : Pol g) (ha : Pol a) (hk : Pol k) (i j : ℕ) :
    Pol fun D n => paidMaterializeBudget (g D n) (a D n) i j (k D n) := by
  dsimp only [paidMaterializeBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_paidMaterializeBudget)

theorem p_chartFuel (hg : Pol g) (ha : Pol a) (i : ℕ) :
    Pol fun D n => chartFuel (g D n) (a D n) i := by
  dsimp only [chartFuel]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_chartFuel)

theorem p_paidRunBudget (hg : Pol g) (ha : Pol a) (hk : Pol k) (hl : Pol l) (i j : ℕ) :
    Pol fun D n => paidRunBudget (g D n) (a D n) i j (k D n) (l D n) := by
  dsimp only [paidRunBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_paidRunBudget)

theorem p_setupBudget (hg : Pol g) (ha : Pol a) (i : ℕ) :
    Pol fun D n => setupBudget (g D n) (a D n) i := by
  dsimp only [setupBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_setupBudget)

theorem p_queryDriverBudget (hb : Pol b) (hl : Pol l) (hc : Pol c) (hw : Pol w) (hu : Pol u) (hv : Pol v) (he : Pol e) (ha : Pol a) (i j : ℕ) :
    Pol fun D n => queryDriverBudget i j (b D n) (l D n) (c D n) (w D n) (u D n) (v D n) (e D n) (a D n) := by
  dsimp only [queryDriverBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_queryDriverBudget)

theorem p_validationBudget (hl : Pol l) (i j p : ℕ) :
    Pol fun D n => validationBudget i j p (l D n) := by
  dsimp only [validationBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_validationBudget)

theorem p_candidateBudget (hl : Pol l) (hc : Pol c) (i j p q : ℕ) :
    Pol fun D n => candidateBudget i j p q (l D n) (c D n) := by
  dsimp only [candidateBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_candidateBudget)

theorem p_generateBudget (hb : Pol b) (hl : Pol l) (hc : Pol c) (i j p q : ℕ) :
    Pol fun D n => generateBudget (b D n) i j p q (l D n) (c D n) := by
  dsimp only [generateBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_generateBudget)

theorem p_ordinaryRowsBudget (hb : Pol b) (hm : Pol m) (i j p q : ℕ) :
    Pol fun D n => ordinaryRowsBudget i j p (b D n) (m D n) q := by
  dsimp only [ordinaryRowsBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_ordinaryRowsBudget)

theorem p_displayBudget (hl : Pol l) (hm : Pol m) (i : ℕ) :
    Pol fun D n => displayBudget i (l D n) (m D n) := by
  dsimp only [displayBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_displayBudget)

theorem p_commonBudget (hl : Pol l) (hm : Pol m) (hk : Pol k) (hw : Pol w) (i : ℕ) :
    Pol fun D n => commonBudget i (l D n) (m D n) (k D n) (w D n) := by
  dsimp only [commonBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_commonBudget)

theorem p_nameBudget (hb : Pol b) (i j : ℕ) :
    Pol fun D n => nameBudget i j (b D n) := by
  dsimp only [nameBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_nameBudget)

theorem p_exteriorBudget (hb : Pol b) (i : ℕ) :
    Pol fun D n => exteriorBudget i (b D n) := by
  dsimp only [exteriorBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_exteriorBudget)

theorem p_passingBudget (hb : Pol b) (hl : Pol l) (hm : Pol m) (hk : Pol k) (hw : Pol w) (i j p : ℕ) :
    Pol fun D n => passingBudget i j p (b D n) (l D n) (m D n) (k D n) (w D n) := by
  dsimp only [passingBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_passingBudget)

theorem p_slotWork (hb : Pol b) (hc : Pol c) (hm : Pol m) (hk : Pol k) (hw : Pol w) (i j : ℕ) :
    Pol fun D n => slotWork i j (b D n) (c D n) (m D n) (k D n) (w D n) := by
  dsimp only [slotWork]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_slotWork)

theorem p_nameCount (hb : Pol b) (i j : ℕ) :
    Pol fun D n => nameCount i j (b D n) := by
  dsimp only [nameCount]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_nameCount)

theorem p_sortBudget (ha : Pol a) (hb : Pol b) (hc : Pol c) (he : Pol e) :
    Pol fun D n => sortBudget (a D n) (b D n) (c D n) (e D n) := by
  dsimp only [sortBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_sortBudget)

theorem p_rankBudget (hu : Pol u) (hv : Pol v) (i j : ℕ) :
    Pol fun D n => rankBudget i j (u D n) (v D n) := by
  dsimp only [rankBudget]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_rankBudget)

theorem p_row_steps (hb : Pol b) (hm : Pol m) (i j : ℕ) :
    Pol fun D n => (ordinaryBounds i (b D n) (m D n)).steps j := by
  dsimp only [ordinaryBounds]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_row_steps)

theorem p_row_count (hb : Pol b) (i j : ℕ) :
    Pol fun D n => (ordinaryBounds i (b D n) (m D n)).count j := by
  dsimp only [ordinaryBounds]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_row_count)

theorem p_row_symbols (hm : Pol m) (i j : ℕ) :
    Pol fun D n => (ordinaryBounds i (b D n) (m D n)).symbols j := by
  dsimp only [ordinaryBounds]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_row_symbols)

theorem p_sortCount (hb : Pol b) (i j : ℕ) :
    Pol fun D n => sortCount (ordinaryBounds i (b D n) (m D n)) i j (b D n) := by
  dsimp only [sortCount]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_sortCount)

theorem p_oneRankCount (hb : Pol b) (i j : ℕ) :
    Pol fun D n => oneRankCount (ordinaryBounds i (b D n) (m D n)) i j (b D n) := by
  dsimp only [oneRankCount]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_oneRankCount)

theorem p_totalRankCount (hb : Pol b) (i j : ℕ) :
    Pol fun D n => totalRankCount (ordinaryBounds i (b D n) (m D n)) i j (b D n) := by
  dsimp only [totalRankCount]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_totalRankCount)

theorem p_oneRankWork (hb : Pol b) (hm : Pol m) (hk : Pol k) (hw : Pol w) (i j : ℕ) :
    Pol fun D n => oneRankWork (ordinaryBounds i (b D n) (m D n)) i j (b D n) (m D n) (k D n) (w D n) := by
  dsimp only [oneRankWork]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_oneRankWork)

theorem p_totalRankWork (hb : Pol b) (hm : Pol m) (hk : Pol k) (hw : Pol w) (i j : ℕ) :
    Pol fun D n => totalRankWork (ordinaryBounds i (b D n) (m D n)) i j (b D n) (m D n) (k D n) (w D n) := by
  dsimp only [totalRankWork]
  repeat pol_step
macro_rules | `(tactic| pol_step) => `(tactic| with_reducible apply p_totalRankWork)

end Budgets

/-- Proposition 3.3, membership: the checked step count is polynomial
in the data cost D and the query length n for fixed fan-out and cap. -/
theorem membership_polynomial (f R : ℕ) :
    ∃ c d : ℕ, ∀ D n, ordinaryRuntime f R D n≤c*(D+n+1)^d := by
  change Pol fun D n => ordinaryRuntime f R D n
  dsimp only [ordinaryRuntime]
  repeat pol_step

/-- The update of the learner is polynomial in the prefix read. -/
theorem update_polynomial (f R : ℕ) :
    ∃ c d : ℕ, ∀ D n, ordinaryRuntime f R D n+6+D*(n+2)≤c*(D+n+1)^d := by
  have h : Pol fun D n => ordinaryRuntime f R D n := membership_polynomial f R
  change Pol fun D n => ordinaryRuntime f R D n+6+D*(n+2)
  repeat pol_step

end P13.RuntimePolynomial
