import P13.IndependentTestLowerBound
import P13.LowerFiniteDepthGrammar
import P13.FanOneSize
import P13.MCFGPostorder
import P13.IndependentClassGrowth

/-! The exact obstruction in the manuscript's good-MCFG interface:
fan-out one, rank two, positive rules, one actual start, finite
counted presentation and successful marked witnesses for each rule. -/
namespace P13.Lower
open P11.FixedTyping P13.Observation MCFG MCFG.FanOne WitnessGrammar OriginalThickness

variable {A S T : Type*} [Semigroup S] [Semigroup T]

/-- A finite counted rule table for the semantic grammar. Rule
membership is exact (the count is not an arbitrary budget). -/
structure CountedMCFG (A N : Type*) where
  grammar : Grammar A N
  start : N
  rootFan : grammar.fan start=1
  ruleTable : Finset (RuleId grammar)
  exactRules : ∀ r, r∈ruleTable ↔ r.2∈grammar.rules r.1

def CountedMCFG.lang {A N : Type*} (G : CountedMCFG A N) : Set (Word A) :=
  G.grammar.positiveLanguage G.start G.rootFan

noncomputable def CountedMCFG.g {A N : Type*} [Fintype N] (G : CountedMCFG A N) : ℕ :=
  max 1 (Fintype.card N+∑ r∈G.ruleTable,ruleCost r)

def CountedMCFG.RuleRankLE {A N : Type*} (G : CountedMCFG A N) (k : ℕ) : Prop :=
  ∀ X (r : Shape A N G.grammar.fan X), r∈G.grammar.rules X → r.rank ≤ k

def CountedMCFG.UsesAllLabels {A N : Type*} (G : CountedMCFG A N) : Prop :=
  ∀ X, ∃ r : Shape A N G.grammar.fan X, r∈G.grammar.rules X

namespace TestCode
variable {t : PosWord A →ₙ* T} {C : Tests T} (c : TestCode t C)

noncomputable def depthCfg (n : ℕ) : GeneralCFG (Unit⊕Fin (n+1)) A :=
  PadGrammar.grammar (depthGrammar c.a c.b c.xi n) c.left c.right (rootDepth n)

theorem depthCfg_width : 0<width c.a c.xi := Nat.mul_pos (by simp [width]) c.base_pos

theorem depthCfg_positive (n : ℕ) : PositiveRules (c.depthCfg n) :=
  PadGrammar.grammar_positive_rhs _ (fun r hr => depth_nonempty_rhs c.length_eq c.depthCfg_width ⟨r,hr⟩)

theorem depthCfg_lang (n : ℕ) : (c.depthCfg n).lang=c.target n := by
  have hI : (depthGrammar c.a c.b c.xi n).initial={rootDepth n} := rfl
  rw [depthCfg,PadGrammar.grammar_lang _ hI,depth_lang,all_grammar_lang]
  ext w
  constructor
  · rintro ⟨_,⟨x,hX,rfl⟩,hw⟩
    exact ⟨x,hX,hw⟩
  · rintro ⟨x,hX,rfl⟩
    exact ⟨_,⟨x,hX,rfl⟩,rfl⟩

theorem depthCfg_size (n : ℕ) : (c.depthCfg n).presentationSize ≤
    (1+5*n)*(2*width c.a c.xi+3)+c.left.length+c.right.length+2 := by
  have h := PadGrammar.grammar_size (depthGrammar c.a c.b c.xi n) c.left c.right (rootDepth n)
  have hD := (depth_size c.a c.b c.xi n).trans (all_grammar_size c.a c.b c.xi n c.length_eq)
  change (c.depthCfg n).presentationSize ≤ (depthGrammar c.a c.b c.xi n).presentationSize+
    c.left.length+c.right.length+2 at h
  omega

theorem depthCfg_thickness (n : ℕ) : RuleThickness (c.depthCfg n) (c.thickness n) := by
  classical
  apply PadGrammar.grammar_rule_thickness _ (by rfl) (depth_rule_thickness c.length_eq c.depthCfg_width)
  obtain ⟨w,hw,hLen⟩ := all_unary_short (n:=n) c.length_eq n le_rfl
  have hShort := parse_map (J:=depthGrammar c.a c.b c.xi n) Prod.snd
    (fun hr => Finset.mem_image.mpr ⟨_,hr,rfl⟩) hw
  have hStart : (cap n (.all n)).2=rootDepth n := by simp [cap,rootDepth]
  exact ⟨w,by simpa only [←hStart] using hShort,
    hLen.le.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem depthCfg_rank (n : ℕ) : RankAtMost (c.depthCfg n) 2 :=
  PadGrammar.grammar_rank _ (by decide) (depth_rank c.a c.b c.xi n)

theorem depthCfg_each_head (n : ℕ) :
    ∀ X, ∃ rhs, (X,rhs)∈(c.depthCfg n).rules :=
  PadGrammar.grammar_each_head _ (depth_each_head c.a c.b c.xi n)

noncomputable def counted (n : ℕ) : CountedMCFG A (Unit⊕Fin (n+1)) where
  grammar := FanOne.grammar (c.depthCfg n)
  start := .inl ()
  rootFan := rfl
  ruleTable := FanOne.ruleTable (c.depthCfg n) (c.depthCfg_positive n)
  exactRules := FanOne.ruleTable_exact (c.depthCfg n) (c.depthCfg_positive n)

theorem counted_lang (n : ℕ) : (c.counted n).lang=c.target n := by
  change {w | ∃ p : Tree (FanOne.grammar (c.depthCfg n)) (.inl ()), treeWord _ p=w}=_
  rw [FanOne.lang_eq _ (by rfl) (c.depthCfg_positive n),c.depthCfg_lang]

theorem counted_good (n : ℕ) : (c.counted n).grammar.Good := FanOne.good _

theorem counted_fan (n : ℕ) (X : Unit⊕Fin (n+1)) : (c.counted n).grammar.fan X=1 := rfl

theorem counted_rank (n : ℕ) : (c.counted n).RuleRankLE 2 :=
  FanOne.grammar_rank _ (c.depthCfg_rank n)

theorem counted_thickness (n : ℕ) :
    ThicknessLE (c.counted n).grammar (c.counted n).start (c.thickness n) :=
  FanOne.thickness _ (c.depthCfg_positive n) (by rfl) (c.depthCfg_thickness n)

theorem counted_each_label (n : ℕ) : (c.counted n).UsesAllLabels := by
  intro X
  obtain ⟨rhs,hR⟩ := c.depthCfg_each_head n X
  exact ⟨shape X rhs (c.depthCfg_positive n (X,rhs) hR),
    FanOne.legal_shape _ hR _⟩

theorem counted_linear (n : ℕ) (hn : 0<n) :
    (c.counted n).g+c.thickness n+1 ≤
      (3+12*(2*width c.a c.xi+3)+6*width c.a c.xi+
        3*c.left.length+3*c.right.length+5)*n := by
  let k := width c.a c.xi
  have h := presentationSize_le (c.depthCfg n) (c.depthCfg_positive n)
  change (c.counted n).g ≤ _ at h
  have hSize := c.depthCfg_size n
  have hCount : Fintype.card (Unit⊕Fin (n+1))=n+2 := by simp; omega
  rw [hCount,max_eq_right (by omega)] at h
  have hS : (1+5*n)*(2*k+3)  ≤  (6*(2*k+3))*n := by
    refine (Nat.mul_le_mul_right (2*k+3) (show 1+5*n ≤ 6*n by omega)).trans_eq ?_
    ac_rfl
  have hT : (4*n+2)*k  ≤  (6*k)*n := by
    exact (Nat.mul_le_mul_right k (show 4*n+2 ≤ 6*n by omega)).trans_eq (by ac_rfl)
  have hP : c.left.length ≤ c.left.length*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c.left.length hn
  have hQ : c.right.length ≤ c.right.length*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c.right.length hn
  change (c.depthCfg n).presentationSize ≤ (1+5*n)*(2*k+3)+c.left.length+c.right.length+2 at hSize
  change (c.counted n).g+(c.left.length+(4*n+2)*k+c.right.length)+1  ≤  _
  change _  ≤  (3+12*(2*k+3)+6*k+3*c.left.length+3*c.right.length+5)*n
  have hEq : (3+12*(2*k+3)+6*k+3*c.left.length+3*c.right.length+5)*n=
      8*n+2*((6*(2*k+3))*n)+(6*k)*n+3*(c.left.length*n)+3*(c.right.length*n) := by ring
  rw [hEq]
  omega

end TestCode

theorem independent_test_good_mcfg_family (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (notF : ¬RestrictedFibreCondition C t) :
    ∃ test∈C, ∃ b : ℕ, ∀ n>0,
      ∃ (G : CountedMCFG A (Unit⊕Fin (n+1))) (τ : ℕ) (w : Word A),
        G.grammar.Good ∧ (∀ X, G.grammar.fan X=1) ∧ G.RuleRankLE 2 ∧ G.UsesAllLabels ∧
        ThicknessLE G.grammar G.start τ ∧ TupleContext.SubUpTo s G.lang 1 ∧
        G.g+τ+1 ≤ b*n ∧ w∈G.lang ∧ 2^n ≤ w.length ∧
        ∀ v∈G.lang, (extendTyping t v∈(fun z : T => (z : WithOne T)) '' test ↔ v=w) := by
  obtain ⟨c⟩ := testCode_exists t onto C notF
  refine ⟨c.test,c.test_mem,3+12*(2*width c.a c.xi+3)+6*width c.a c.xi+
    3*c.left.length+3*c.right.length+5,?_⟩
  intro n hn
  have hLang := c.counted_lang n
  have hE : c.exceptional n∈c.target n := ⟨_,SourceParser.fullWord_mem n,rfl⟩
  obtain ⟨_,_,_,hLen⟩ := c.passing_exponential n
  refine ⟨c.counted n,c.thickness n,c.exceptional n,c.counted_good n,c.counted_fan n,
    c.counted_rank n,c.counted_each_label n,c.counted_thickness n,?_,c.counted_linear n hn,
    hLang.symm ▸ hE,hLen _ hE ((c.passing_unique hE).mpr rfl),?_⟩
  · exact (subUpTo_one_iff s _).mpr (hLang.symm ▸ c.subOne_target s n)
  · intro v hv
    exact c.passing_unique (hLang ▸ hv)

/-- Exact native grammar version of the rank-two one-slot necessity
in Theorem 2.4. The polynomial must be uniform over the labels. -/
theorem good_mcfg_rankTwo_oneSlot_implies_fibreCondition
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T)
    (poly : ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ)
      (test : Set T), test∈C → G.grammar.Good → (∀ X, G.grammar.fan X=1) →
      G.RuleRankLE 2 → G.UsesAllLabels → ThicknessLE G.grammar G.start τ →
      TupleContext.SubUpTo s G.lang 1 →
      (∃ w∈G.lang, extendTyping t w∈(fun z : T => (z : WithOne T)) '' test) →
      ∃ w∈G.lang, extendTyping t w∈(fun z : T => (z : WithOne T)) '' test ∧
        w.length ≤ c*(G.g+τ+1)^d) :
    RestrictedFibreCondition C t := by
  classical
  by_contra h
  obtain ⟨test,hTest,b,hard⟩ := independent_test_good_mcfg_family s t onto C h
  obtain ⟨c,d,hl⟩ := poly
  obtain ⟨n,hn,hnBig⟩ := exists_exponential_beats_monomial (c*b^d) d
  obtain ⟨G,τ,w,hGood,hFan,hRank,hAll,hThick,hS,hSize,hW,hWLen,hOnly⟩ := hard n hn
  obtain ⟨v,hV,hVTest,hVLen⟩ := hl (N:=Unit⊕Fin (n+1)) G τ test hTest hGood hFan
    hRank hAll hThick hS ⟨w,hW,(hOnly w hW).mpr rfl⟩
  have he := (hOnly v hV).mp hVTest
  subst v
  have hu := hVLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hSize d))
  rw [mul_pow,←Nat.mul_assoc] at hu
  exact (Nat.not_lt_of_ge (hWLen.trans hu)) hnBig

end P13.Lower
