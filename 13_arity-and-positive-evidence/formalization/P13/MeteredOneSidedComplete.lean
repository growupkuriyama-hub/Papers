import P13.MeteredComputedInclusion
import P13.MeteredReducedOperator

/-! Polynomial one-sided inclusion with the left rule thickness
computed internally. Both the logical result and the bit bound of
the min-plus computations hold for the same explicit implementation. -/
namespace P13.Comparison.Metered

open P11.FixedTyping P11.WordWork P13.Lower P13.TupleContext P13.Collect P13.Completion
open P13.MCFG P13.MCFG.FanOne P13.MCFG.MarkedThickness P13.MCFG.MarkedThickness.Metered
open P13.MCFG.TupleLearning.NativeLearner P13.Collect.BoundedWordEnumeration.Metered
open P13.MCFG.TupleLearning.NativeLearner.Metered (invBudget_mono_len)

theorem inclusionBudget_mono_len (m C g h f₁ f₂ R₁ R₂ : ℕ) {n l : ℕ} (hn : n≤l) :
    inclusionBudget m C g h n f₁ f₂ R₁ R₂ ≤ inclusionBudget m C g h l f₁ f₂ R₁ R₂ := by
  unfold inclusionBudget
  apply Nat.add_le_add
  · exact Nat.add_le_add_right (invBudget_mono_len _ _ _ hn) 2
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) _)
      (Nat.add_le_add_right (Nat.add_le_add (queryBudget_mono_len g f₁ R₁ hn)
        (queryBudget_mono_len h f₂ R₂ hn)) 3)

theorem comparisonBound_mono_left (c D g : ℕ) {t T : ℕ} (h : t≤T) :
    comparisonBound c D g t≤comparisonBound c D g T := by
  unfold comparisonBound
  gcongr

theorem marked_intermediate_bits {A N : Type} [Fintype N] {n : ℕ}
    (G : CountedMCFG A N) (e : (N×Bool) ≃ Fin n)
    [DecidableEq (RuleId G.grammar)] (roster : List (RuleId G.grammar))
    (hn : roster.Nodup) (hr : ∀ r,r∈roster ↔ r∈G.ruleTable)
    (q : Fin roster.length) (k : ℕ) (hk : k≤n) (x : Fin n) (v : ℕ)
    (hv : ((WeightedDerivation.Meter.run (records G e roster q).value k).value).get x=
      WeightedDerivation.liftCost v) :
    v<2^((Nat.log 2 (G.g+1)+1)*(2*G.g+1)+1) := by
  rw [WeightedDerivation.Meter.run_exact,records_exact G e roster q hn hr] at hv
  exact finite_cell_bits G e (roster.get q) k hk x v hv

def oneSidedBudget (m C g h c D T f₁ f₂ R₁ R₂ : ℕ) :=
  thicknessBudget g f₁ R₁+sizeBudget g f₁+
    inclusionBudget m C g h (comparisonBound c D g T) f₁ f₂ R₁ R₂+D+9

theorem oneSidedFull {A : Type} {S : Type*} [DecidableEq A] [Fintype A]
    [Semigroup S] [Fintype S] [DecidableEq S]
    (s : PosWord A→ₙ* S) {f h : ℕ} (hf : 0<f) (hfh : f≤h) (hTwo : 2≤h)
    (onto : Function.Surjective s) :
    ∃ (bs : List (Word A)) (c D : ℕ),
      ∀ {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {n : ℕ}
        (G : CountedMCFG A N) (H : CountedMCFG A M) (names : (N×Bool) ≃ Fin n)
        [DecidableEq (RuleId G.grammar)]
        (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar))
        (e e' : Bool) (B f₂ R₁ R₂ : ℕ),
        left.Nodup → right.Nodup → (∀ r,r∈left ↔ r∈G.ruleTable) → (∀ r,r∈right ↔ r∈H.ruleTable) →
        (∀ X,H.grammar.fan X≤f₂) → G.RuleRankLE R₁ → H.RuleRankLE R₂ →
        Admitted s G B f h → SubUpTo s (withEmpty H.lang e') h →
        let ans := computedCheck G H names left right f f₂ e e' bs c D
        (ans.value=some true ↔ withEmpty G.lang e⊆withEmpty H.lang e') ∧
        ans.steps≤oneSidedBudget bs.length (blockMass bs) G.g H.g c D B f f₂ R₁ R₂ := by
  obtain ⟨bs,c,D,he⟩ := computedCheck_correct s hf hfh hTwo onto
  refine ⟨bs,c,D,?_⟩
  intro N M _ _ _ _ n G H names _ left right e e' B f₂ R₁ R₂ hl hr hL hR hf₂ hR₁ hR₂ hA hH
  refine ⟨he G H names left right e e' B f₂ hl hL hR hf₂ hA hH,?_⟩
  obtain ⟨T,hT,hB⟩ := finite_of_bound G names hA.2.2.2.2.1
  have h := computedCheck_bound G H names left right hl hr hL hR f f₂ R₁ R₂ hA.2.1 hf₂ hR₁ hR₂
    e e' bs c D T hT
  have hBT : max 1 T≤B := max_le hA.2.2.2.1 hB
  have hm := inclusionBudget_mono_len bs.length (blockMass bs) G.g H.g f f₂ R₁ R₂
    (comparisonBound_mono_left c D G.g hBT)
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hm _) _) _)

end P13.Comparison.Metered
