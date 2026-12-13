import P13.LowerAllRuleThickness
import P13.LowerPadGrammar
import P13.LowerExponentialDominates

/-! The one-hole independent-test obstruction on actual rank-two
literal CFGs. Both presentation size and successful rule-use
thickness are linear, and the unique permitted completion is long. -/
namespace P13.Lower
open P11.FixedTyping P13.Observation P13.OriginalThickness WitnessGrammar

variable {A S T : Type*} [Semigroup S] [Semigroup T]

namespace TestCode
variable {t : PosWord A →ₙ* T} {C : Tests T} (c : TestCode t C)

noncomputable def grammar (n : ℕ) : GeneralCFG (Unit⊕Bounded n) A :=
  PadGrammar.grammar (allGrammar c.a c.b c.xi n) c.left c.right (cap n (.all n))

def thickness (n : ℕ) : ℕ := c.left.length+(4*n+2)*width c.a c.xi+c.right.length

theorem grammar_lang (n : ℕ) : (c.grammar n).lang=c.target n := by
  have hi : (allGrammar c.a c.b c.xi n).initial={cap n (.all n)} := rfl
  rw [TestCode.grammar,PadGrammar.grammar_lang (allGrammar c.a c.b c.xi n) (P:=c.left) (Q:=c.right) hi,all_grammar_lang]
  ext z
  constructor
  · rintro ⟨_,⟨x,hX,rfl⟩,hz⟩
    exact ⟨x,hX,hz⟩
  · rintro ⟨x,hX,rfl⟩
    exact ⟨_,⟨x,hX,rfl⟩,rfl⟩

theorem grammar_rank (n : ℕ) : RankAtMost (c.grammar n) 2 :=
  PadGrammar.grammar_rank _ (by decide) (all_grammar_rank c.a c.b c.xi n)

theorem grammar_size (n : ℕ) :
    (c.grammar n).presentationSize  ≤  (1+5*n)*(2*width c.a c.xi+3)+c.left.length+c.right.length+2 := by
  have h := PadGrammar.grammar_size (allGrammar c.a c.b c.xi n) c.left c.right (cap n (.all n))
  have h' := all_grammar_size c.a c.b c.xi n c.length_eq
  change (c.grammar n).presentationSize  ≤  _ at h
  omega

theorem grammar_thickness (n : ℕ) : RuleThickness (c.grammar n) (c.thickness n) := by
  have hd : 0<width c.a c.xi := Nat.mul_pos (by simp [width]) c.base_pos
  have ht := all_rule_thickness (n:=n) c.length_eq hd
  apply PadGrammar.grammar_rule_thickness _ (by rfl) ht
  obtain ⟨w,hw,hlen⟩ := all_unary_short (n:=n) c.length_eq n le_rfl
  exact ⟨w,hw,hlen.le.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem grammar_linear (n : ℕ) (hn : 0<n) :
    (c.grammar n).presentationSize+c.thickness n+1 ≤
      (6*(2*width c.a c.xi+3)+6*width c.a c.xi+2*c.left.length+2*c.right.length+3)*n := by
  let k := width c.a c.xi
  have hs := c.grammar_size n
  have hh := Nat.mul_le_mul_right (2*k+3) (show 1+5*n ≤ 6*n by omega)
  have ht := Nat.mul_le_mul_right k (show 4*n+2 ≤ 6*n by omega)
  have hP : c.left.length ≤ c.left.length*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c.left.length hn
  have hQ : c.right.length ≤ c.right.length*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c.right.length hn
  have hN : 3 ≤ 3*n := by omega
  change (c.grammar n).presentationSize+(c.left.length+(4*n+2)*k+c.right.length)+1  ≤  _
  change _  ≤  (6*(2*k+3)+6*k+2*c.left.length+2*c.right.length+3)*n
  have hS : (6*n)*(2*k+3)=(6*(2*k+3))*n := by ac_rfl
  have hT : (6*n)*k=(6*k)*n := by ac_rfl
  rw [hS] at hh
  rw [hT] at ht
  change (c.grammar n).presentationSize  ≤  (1+5*n)*(2*k+3)+c.left.length+c.right.length+2 at hs
  have he : (6*(2*k+3)+6*k+2*c.left.length+2*c.right.length+3)*n=
    (6*(2*k+3))*n+(6*k)*n+2*(c.left.length*n)+2*(c.right.length*n)+3*n := by ring
  rw [he]
  omega

end TestCode

/-- A single test and a single coefficient work at all depths. -/
theorem independent_test_lower_family (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (notF : ¬RestrictedFibreCondition C t) :
    ∃ (test : Set T), test∈C ∧ ∃ b : ℕ, ∀ n>0,
      ∃ (G : GeneralCFG (Unit⊕Bounded n) A) (τ : ℕ) (w : Word A),
        RankAtMost G 2 ∧ RuleThickness G τ ∧ SubOne G.lang s ∧
        G.presentationSize+τ+1 ≤ b*n ∧ w∈G.lang ∧ 2^n ≤ w.length ∧
        ∀ v∈G.lang, (extendTyping t v∈(fun z : T => (z : WithOne T)) '' test ↔ v=w) := by
  obtain ⟨c⟩ := testCode_exists t onto C notF
  refine ⟨c.test,c.test_mem,6*(2*width c.a c.xi+3)+6*width c.a c.xi+2*c.left.length+2*c.right.length+3,?_⟩
  intro n hn
  have h := c.grammar_lang n
  have hW : c.exceptional n∈(c.grammar n).lang := by rw [h]; exact ⟨_,SourceParser.fullWord_mem n,rfl⟩
  have hL : 2^n ≤ (c.exceptional n).length := by
    obtain ⟨w,hw,_,ha⟩ := c.passing_exponential n
    exact ha _ (by rwa [h] at hW) ((c.passing_unique (by rwa [h] at hW)).mpr rfl)
  refine ⟨c.grammar n,c.thickness n,c.exceptional n,c.grammar_rank n,c.grammar_thickness n,
    h.symm ▸ c.subOne_target s n,c.grammar_linear n hn,hW,hL,?_⟩
  intro v hv
  exact c.passing_unique (by rwa [h] at hv)

/-- Contrapositive of the one-hole rank-two, one-slot upper bound.
The size parameter is the original CFG, and thickness is defined
by actual successful rule uses, with the floor of one. -/
theorem rankTwo_oneSlot_implies_fibreCondition (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T)
    (poly : ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : GeneralCFG N A) (τ : ℕ)
      (test : Set T), test∈C → RankAtMost G 2 → RuleThickness G τ → SubOne G.lang s →
      (∃ w∈G.lang, extendTyping t w∈(fun z : T => (z : WithOne T)) '' test) →
      ∃ w∈G.lang, extendTyping t w∈(fun z : T => (z : WithOne T)) '' test ∧
        w.length ≤ c*(G.presentationSize+τ+1)^d) :
    RestrictedFibreCondition C t := by
  classical
  by_contra h
  obtain ⟨test,hTest,b,hard⟩ := independent_test_lower_family s t onto C h
  obtain ⟨c,d,hl⟩ := poly
  obtain ⟨n,hn,hnBig⟩ := exists_exponential_beats_monomial (c*b^d) d
  obtain ⟨G,τ,w,hRank,hThick,hS,hSize,hW,hWLen,hOnly⟩ := hard n hn
  obtain ⟨v,hV,hVTest,hVLen⟩ := hl (N:=Unit⊕Bounded n) G τ test hTest hRank hThick hS ⟨w,hW,(hOnly w hW).mpr rfl⟩
  have he := (hOnly v hV).mp hVTest
  subst v
  have hu := hVLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hSize d))
  rw [mul_pow,←Nat.mul_assoc] at hu
  exact (Nat.not_lt_of_ge (hWLen.trans hu)) hnBig

end P13.Lower
