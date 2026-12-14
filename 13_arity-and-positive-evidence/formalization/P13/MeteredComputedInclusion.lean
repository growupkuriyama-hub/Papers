import P13.MeteredInclusion
import P13.MeteredMarkedThickness

/-! Compose counted input, exact least left thickness, product-cover
enumeration, and both metered membership tests. The decision does not
read a right thickness or accept a guessed left thickness. -/
namespace P13.Comparison.Metered

open P11.FixedTyping P11.WordWork P13.Lower P13.TupleContext P13.Collect
open P13.MCFG P13.MCFG.FanOne P13.MCFG.MarkedThickness P13.MCFG.QueryChart P13.Completion
open P13.MCFG.MarkedThickness.Metered P13.MCFG.TupleLearning.NativeLearner
open P13.Collect.BoundedWordEnumeration.Metered
open scoped BigOperators

variable {A N M : Type} [DecidableEq A] [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

local instance comparisonWordEq : DecidableEq (Word A) := fun u v =>
  decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def ruleMeasure (G : CountedMCFG A N) (r : RuleId G.grammar) : Work ℕ :=
  let rows := List.ofFn r.2.template.body
  let nodes := rows.flatten.length
  ⟨1+r.2.rank+nodes,rows.length+2*nodes+3⟩

omit [DecidableEq A] [Fintype N] [DecidableEq N] in
theorem ruleMeasure_exact (G : CountedMCFG A N) (r : RuleId G.grammar) :
    (ruleMeasure G r).value=ruleCost r := by
  unfold ruleMeasure ruleCost
  dsimp only
  have h := P13.IntervalMerge.variable_letter_count (List.ofFn r.2.template.body).flatten
  omega

def sumMeasure (G : CountedMCFG A N) : List (RuleId G.grammar)→Work ℕ
  | [] => ⟨0,1⟩
  | r::rs =>
    let x := ruleMeasure G r
    let t := sumMeasure G rs
    ⟨x.value+t.value,x.steps+t.steps+1⟩

omit [DecidableEq A] [Fintype N] [DecidableEq N] in
theorem sumMeasure_exact (G : CountedMCFG A N) [DecidableEq (RuleId G.grammar)]
    (rs : List (RuleId G.grammar)) (hn : rs.Nodup) :
    (sumMeasure G rs).value=∑ r∈rs.toFinset,ruleCost r := by
  induction rs with
  | nil => simp [sumMeasure]
  | cons r rs ih =>
    rw [List.nodup_cons] at hn
    simp only [sumMeasure,ruleMeasure_exact,ih hn.2,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hn.1)]

def measuredSize (G : CountedMCFG A N) (rs : List (RuleId G.grammar)) : Work ℕ :=
  let x := sumMeasure G rs
  ⟨max 1 (Fintype.card N+x.value),Fintype.card N+x.steps+2⟩

omit [DecidableEq A] [DecidableEq N] in
theorem measuredSize_exact (G : CountedMCFG A N) [DecidableEq (RuleId G.grammar)]
    (rs : List (RuleId G.grammar)) (hn : rs.Nodup) (hr : ∀ r,r∈rs ↔ r∈G.ruleTable) :
    (measuredSize G rs).value=G.g := by
  have he : rs.toFinset=G.ruleTable := Finset.ext (by simp [hr])
  unfold measuredSize
  simp only [sumMeasure_exact G rs hn,he]
  rfl

def sizeBudget (g f : ℕ) := 3+g+g*(f+2*g+4)

omit [DecidableEq A] [DecidableEq N] in
theorem measuredSize_steps (G : CountedMCFG A N) (rs : List (RuleId G.grammar))
    (hn : rs.Nodup) (hr : ∀ r,r∈rs ↔ r∈G.ruleTable) (f : ℕ) (hf : ∀ X,G.grammar.fan X≤f) :
    (measuredSize G rs).steps≤sizeBudget G.g f := by
  have hLen : rs.length≤G.g := by
    classical
    rw [←List.toFinset_card_of_nodup hn,show rs.toFinset=G.ruleTable from Finset.ext (by simp [hr])]
    exact original_rules_le G
  have hS (is : List (RuleId G.grammar)) (hi : ∀ r∈is,r∈G.ruleTable) :
      (sumMeasure G is).steps≤1+is.length*(f+2*G.g+4) := by
    induction is with
    | nil => simp [sumMeasure]
    | cons r ys ih =>
      have hs := ih (fun r hr => hi r (List.mem_cons_of_mem _ hr))
      have hBody := rule_literal_len G r (hi r List.mem_cons_self)
      have hFan := hf r.1
      simp only [sumMeasure,ruleMeasure,List.length_ofFn,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have h := hS rs (fun r h => (hr r).mp h)
  have h' := Nat.mul_le_mul_right (f+2*G.g+4) hLen
  have hN := G.card_le
  unfold measuredSize sizeBudget
  dsimp only
  omega

def computedCheck {n : ℕ} (G : CountedMCFG A N) (H : CountedMCFG A M) (names : (N×Bool) ≃ Fin n)
    (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar))
    (f₁ f₂ : ℕ) (e e' : Bool) (bs : List (Word A)) (c D : ℕ) : Work (Option Bool) :=
  let t := measuredThickness G names left
  let g := measuredSize G left
  let out : Work (Option Bool) := WithTop.recTopCoe (Work.ret none) (fun T =>
    let R := boundedCheck G H left right f₁ f₂ e e' bs (comparisonBound c D g.value (max 1 T))
    ⟨some R.value,R.steps+D+8⟩) t.value
  ⟨out.value,t.steps+g.steps+out.steps+1⟩

theorem computedCheck_bound {n : ℕ} (G : CountedMCFG A N) (H : CountedMCFG A M) (names : (N×Bool) ≃ Fin n)
    [DecidableEq (RuleId G.grammar)]
    (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar))
    (hl : left.Nodup) (hr : right.Nodup)
    (hL : ∀ r,r∈left ↔ r∈G.ruleTable) (hR : ∀ r,r∈right ↔ r∈H.ruleTable)
    (f₁ f₂ R₁ R₂ : ℕ) (hf₁ : ∀ X,G.grammar.fan X≤f₁) (hf₂ : ∀ X,H.grammar.fan X≤f₂)
    (hR₁ : G.RuleRankLE R₁) (hR₂ : H.RuleRankLE R₂)
    (e e' : Bool) (bs : List (Word A)) (c D T : ℕ)
    (hT : thickness G names=WeightedDerivation.liftCost T) :
    (computedCheck G H names left right f₁ f₂ e e' bs c D).steps≤
      thicknessBudget G.g f₁ R₁+sizeBudget G.g f₁+
      inclusionBudget bs.length (blockMass bs) G.g H.g (comparisonBound c D G.g (max 1 T))
        f₁ f₂ R₁ R₂+D+9 := by
  have t := thickness_steps G names left hl hL f₁ R₁ hf₁ hR₁
  have g := measuredSize_steps G left hl hL f₁ hf₁
  have he := (thickness_exact G names left hl hL).trans hT
  have hg := measuredSize_exact G left hl hL
  have hi := boundedCheck_steps G H left right hl hr hL hR f₁ f₂ R₁ R₂ hf₁ hf₂ hR₁ hR₂
    e e' bs (comparisonBound c D G.g (max 1 T))
  unfold computedCheck
  dsimp only
  rw [he,hg]
  change _+_+((boundedCheck G H left right f₁ f₂ e e' bs (comparisonBound c D G.g (max 1 T))).steps+D+8)+1≤_
  omega

theorem computedCheck_correct {S : Type*} [Fintype A] [Semigroup S] [Fintype S] [DecidableEq S]
    (s : PosWord A→ₙ* S) {f h : ℕ} (hf : 0<f) (hfh : f≤h) (hTwo : 2≤h)
    (onto : Function.Surjective s) :
    ∃ (bs : List (Word A)) (c D : ℕ),
      ∀ {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {n : ℕ}
        (G : CountedMCFG A N) (H : CountedMCFG A M) (names : (N×Bool) ≃ Fin n)
        [DecidableEq (RuleId G.grammar)]
        (left : List (RuleId G.grammar)) (right : List (RuleId H.grammar))
        (e e' : Bool) (B f₂ : ℕ),
        left.Nodup → (∀ r,r∈left ↔ r∈G.ruleTable) → (∀ r,r∈right ↔ r∈H.ruleTable) →
        (∀ X,H.grammar.fan X≤f₂) → Admitted s G B f h → SubUpTo s (withEmpty H.lang e') h →
        ((computedCheck G H names left right f f₂ e e' bs c D).value=some true ↔
          withEmpty G.lang e⊆withEmpty H.lang e') := by
  obtain ⟨Reg,bs,c,D,hCover,hBound⟩ := one_sided_semantic s hf hfh hTwo onto
  refine ⟨bs,c,D,?_⟩
  intro N M _ _ _ _ n G H names _ left right e e' B f₂ hl hL hR hf₂ hA hH
  obtain ⟨T,hT,_⟩ := finite_of_bound G names hA.2.2.2.2.1
  have ht := (least_of_finite G names hT).1
  have hNew : Admitted s G (max 1 T) f h :=
    ⟨hA.1,hA.2.1,hA.2.2.1,(Nat.zero_lt_succ 0).trans_le (le_max_left ..),
      fun X r hr => by
        obtain ⟨tree,hu,hb⟩ := ht X r hr
        exact ⟨tree,hu,hb.trans (le_max_right ..)⟩,hA.2.2.2.2.2⟩
  have he := (thickness_exact G names left hl hL).trans hT
  have hg := measuredSize_exact G left hl hL
  unfold computedCheck
  dsimp only
  rw [he,hg]
  change some (boundedCheck G H left right f f₂ e e' bs (comparisonBound c D G.g (max 1 T))).value=some true ↔ _
  rw [Option.some.injEq,boundedCheck_exact G H left right hL hR f f₂ hA.2.1 hf₂]
  constructor
  · intro hall
    apply (hBound G (max 1 T) e _ hNew hH).mpr
    intro w hw
    exact hall w (hCover w hw.2.1) hw.2.2 hw.1
  · intro hall w _ _ hw
    exact hall hw

end P13.Comparison.Metered
