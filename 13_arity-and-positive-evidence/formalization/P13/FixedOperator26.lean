import P13.EditionDec26
import P13.PrintedEnlargedEvidence
import P11.GuardedBlocks

/-! A specific executable operator, fixed before the target or the
presentation. No noncomputable selection of a grammar, regular expression
or test language occurs in the definition. -/
namespace P13.EditionDec26
open P11 P11.FixedTyping P11.FixedTyping.DirectWordRec
open P13.MainEvidence P13.Observation P13.TupleContext P13.NativeUnrestrictedOperator
open P13.MCFG.TupleLearning.NativeLearner P13.Completion P13.Lower
variable {A S : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))
local instance : DecidableEq (Word A) := wordListDecEq

def totalTyping (s : PosWord A →ₙ* S) : Word A →* WithOne S :=
  FreeMonoid.lift fun a => (s (letter a) : WithOne S)

omit [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] in
theorem totalTyping_eq (s : PosWord A →ₙ* S) : totalTyping s = extendTyping s := by
  ext a
  rw [totalTyping,FreeMonoid.lift_eval_of]
  exact (extendTyping_pos s (letter a)).symm

def fixedOperator (s : PosWord A →ₙ* S) {f : ℕ} (hf : 0<f) (h : ℕ) (alphabet : List A) : Operator A :=
  if 2≤h then
    ⟨OrdinaryCode A f,uncappedCode hf s alphabet,codeLanguage,
      uncappedAccepts hf s alphabet,uncappedAccepts_exact hf s alphabet⟩
  else
    let M := executableMachine (totalTyping s)
    ⟨Finset (Word A),id,M.lang,M.accepts,M.correct⟩

private theorem budget (C D g T : ℕ) :
    2*T+max 1 g*(C*(g+T+1)^D)+1 ≤ (3+C)*(g+T+1)^(D+1) := by
  let B := g+T+1
  have hg : max 1 g≤B := by dsimp [B]; omega
  have hB : 0<B := by dsimp [B]; omega
  have hB1 : B≤B^(D+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hB (show 1≤D+1 by omega)
  have ht : T+1≤B^(D+1) := (show T+1≤B by dsimp [B]; omega).trans hB1
  have h : max 1 g*(C*B^D)≤C*B^(D+1) := by
    refine (Nat.mul_le_mul_right (C*B^D) hg).trans_eq ?_
    rw [pow_succ]
    ac_rfl
  change 2*T+max 1 g*(C*B^D)+1 ≤ (3+C)*B^(D+1)
  rw [Nat.add_mul]
  omega

theorem fixed_operator_iff [Nonempty S] [Encodable (Word A)]
    (I : MinimalIdeal S) (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (alphabet : List A) (all : ∀ a, a∈alphabet) :
    let op := fixedOperator s hf h alphabet
    (op.valid s h ∧ HasSamples op s f h) ↔ 2≤h ∨ FibreCondition I s := by
  constructor
  · intro hOp
    exact (theorem_2_6 I s hf hfh onto).2.1.mp ⟨_,hOp.2⟩
  intro ok
  by_cases ht : 2≤h
  · simp only [fixedOperator,if_pos ht]
    obtain ⟨_,C,D,g,k,hs⟩ := uncapped_reduced_samples s onto hf hfh ht alphabet all
    refine ⟨uncappedCode_valid hf s alphabet all hfh ht,g*(3+C)^(k+1),(D+1)*(k+1),?_⟩
    intro N _ G T e hAdm
    obtain ⟨F,hc,_,_,hp⟩ := hs G T e hAdm
    refine ⟨F,hc,hp.trans ?_⟩
    refine (Nat.mul_le_mul_left g (Nat.pow_le_pow_left (budget C D G.g T) (k+1))).trans_eq ?_
    rw [mul_pow,←pow_mul]
    exact (Nat.mul_assoc _ _ _).symm
  · have he : h=1 := by omega
    have ef : f=1 := by omega
    subst h
    subst f
    simp only [fixedOperator,if_neg ht,totalTyping_eq]
    refine ⟨?_,?_⟩
    · intro D Q hQ hD
      have hS := word_soundness_and_coverage hD
        ((subAt_one_iff s Q).mp (hQ 1 (by decide) (by decide)))
      exact ⟨hS.2,hS.1⟩
    obtain ⟨c,hs⟩ := OneHole.one_hole_native_samples s onto
      ((all_tests_iff_paper11 I s).mpr (ok.resolve_left ht))
    refine ⟨c+1,8,?_⟩
    intro N _ G T e hAdm
    obtain ⟨F,hc,hp⟩ := hs G T e hAdm
    exact ⟨F,hc,hp.trans (cost_shift c G.g T)⟩


/-- The first-repeat learner for this very operator. -/
def fixedLearner (op : Operator A) : List (Word A) → op.H :=
  OperatorTexts.hypothesis op.build op.lang op.accepts op.correct

theorem fixed_learner_iff [Nonempty S] [Encodable (Word A)]
    (I : MinimalIdeal S) (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (alphabet : List A) (all : ∀ a, a∈alphabet) :
    let op := fixedOperator s hf h alphabet
    (∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ) (e : Bool),
      Admitted s G T f h → (withEmpty G.lang e).Nonempty →
      TxtExOn (fixedLearner op) op.lang (withEmpty G.lang e) ∧
        ∃ seq, SemanticLock (fixedLearner op) op.lang (withEmpty G.lang e) seq ∧
          seqCost seq≤c*(G.g+T+1)^d) ↔ 2≤h ∨ FibreCondition I s := by
  intro op
  constructor
  · intro hLock
    exact (theorem_2_6 I s hf hfh onto).2.2.1.mp ⟨op.H,fixedLearner op,op.lang,hLock⟩
  · intro ok
    obtain ⟨hV,c,d,hData⟩ := (fixed_operator_iff I s hf hfh onto alphabet all).mpr ok
    refine ⟨2*c,d,?_⟩
    intro N _ G T e hAdm hNE
    obtain ⟨F,hChar,hCost⟩ := hData G T e hAdm
    have hSub := withEmpty_promised s e hAdm.2.2.2.2.2
    have hEmpty : (∅ : Set (Word A))∈{L : Set (Word A) | SubUpTo s L h} := by
      intro d _ _ x y _ hs
      obtain ⟨E,hE,_⟩ := hs
      exact (show False from hE).elim
    obtain ⟨a,ha,_,hLock,hS⟩ := OperatorTexts.cheapest_repeat op.build op.lang op.accepts op.correct
      hV hEmpty hNE hChar (fun w => w.length+1)
    refine ⟨OperatorTexts.identifies _ _ _ _ hV hSub hChar,F.toList++[a],hLock,?_⟩
    change (List.map (fun w => w.length+1) (F.toList++[a])).sum≤_
    rw [hS,Nat.mul_assoc,Nat.two_mul]
    have hOne : a.length+1≤cost F :=
      Finset.single_le_sum (f:=fun (w : Word A) => w.length+1) (fun _ _ => Nat.zero_le _) ha
    exact Nat.add_le_add hCost (hOne.trans hCost)

end P13.EditionDec26
