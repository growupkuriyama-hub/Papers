import P13.TwoHoleGeneralEvidence
import P13.OneHoleGeneralEvidence
import P13.DiagonalEvidenceNecessity

/-! The four evidence obligations of Theorem 2.3. All polynomial
estimates are stated as C(g+T+1)^D. The positive construction uses an
actual executable compiler with a membership check, whereas the
negative side may quantify over any successful operator or learner. -/
namespace P13.MainEvidence
open P11 P11.FixedTyping P11.FixedTyping.DirectWordRec
open P13.Lower P13.TupleContext P13.Completion P13.Observation
open P13.MCFG.SparseConversion P13.MCFG.TupleLearning.NativeLearner

variable {A : Type} {S : Type*} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]

local instance mainWordEq : DecidableEq (Word A) := wordListDecEq
local instance : DecidableEq (WithOne S) := inferInstanceAs (DecidableEq (Option S))

def cost (F : Finset (Word A)) : ℕ := ∑ w∈F,(w.length+1)
def seqCost (l : List (Word A)) : ℕ := (l.map (fun w => w.length+1)).sum

structure Operator (A : Type) where
  H : Type
  build : Finset (Word A)→H
  lang : H→Set (Word A)
  accepts : Finset (Word A)→Word A→Bool
  correct : ∀ K w, accepts K w=true ↔ w∈lang (build K)

abbrev Operator.valid (op : Operator A) (s : PosWord A →ₙ* S) (h : ℕ) :=
  OperatorTexts.Valid op.build op.lang {L | SubUpTo s L h}

def HasSamples (op : Operator A) (s : PosWord A →ₙ* S) (f h : ℕ) :=
  ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ) (e : Bool),
    Admitted s G T f h → ∃ F : Finset (Word A),
      OperatorTexts.Characteristic op.build op.lang (withEmpty G.lang e) F ∧ cost F≤c*(G.g+T+1)^d

def RepBound (s : PosWord A →ₙ* S) (f h : ℕ) : Prop :=
  ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ),
    Admitted s G T f h → ∀ (X : N) (types : Fin (G.grammar.fan X)→S),
      (∃ t : MCFG.Tree G.grammar X, type s t.eval=types) →
      ∃ y : Tuple A (G.grammar.fan X), type s y=types ∧ totalLength y≤c*(G.g+T+1)^d ∧
        ∀ t : MCFG.Tree G.grammar X, type s t.eval=types → typedEquiv s G.lang t.eval y

def CharBound (s : PosWord A →ₙ* S) (f h : ℕ) : Prop :=
  ∃ op : Operator A, HasSamples op s f h

def LockBound (s : PosWord A →ₙ* S) (f h : ℕ) : Prop :=
  ∃ (H : Type) (hyp : List (Word A)→H) (lang : H→Set (Word A)) (c d : ℕ),
    ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ) (e : Bool),
      Admitted s G T f h → (withEmpty G.lang e).Nonempty →
      TxtExOn hyp lang (withEmpty G.lang e) ∧
        ∃ seq, SemanticLock hyp lang (withEmpty G.lang e) seq ∧ seqCost seq≤c*(G.g+T+1)^d

def ForceBound (s : PosWord A →ₙ* S) (f h : ℕ) : Prop :=
  ∃ c d : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (T : ℕ) (e : Bool),
    Admitted s G T f h → ∃ F : Finset (Word A),
      (F : Set (Word A))⊆withEmpty G.lang e ∧ cost F≤c*(G.g+T+1)^d ∧
      ∀ Q : Set (Word A), SubUpTo s Q h → (F : Set (Word A))⊆Q → withEmpty G.lang e⊆Q

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem empty_target_zero_evidence (op : Operator A) (s : PosWord A →ₙ* S) (h : ℕ)
    (hV : op.valid s h) :
    OperatorTexts.Characteristic op.build op.lang ∅ ∅ ∧ cost (∅ : Finset (Word A))=0 ∧
      ¬∃ t : ℕ→Word A, IsText ∅ t := by
  have hEmpty : (∅ : Set (Word A))∈{L : Set (Word A) | SubUpTo s L h} := by
    intro d _ _ x y _ hs
    obtain ⟨E,hE,_⟩ := hs
    exact (show False from hE).elim
  exact ⟨OperatorTexts.empty_target_characteristic _ _ hV hEmpty,by simp [cost],
    OperatorTexts.empty_target_has_no_text⟩

omit [Fintype S] in
theorem rec_op (s : PosWord A →ₙ* S) :
    ∃ op : Operator A, op.valid s 1 ∧
      ∀ L F, P11.FixedTyping.NullableBinaryCFG.Characteristic (extendTyping s) L F →
        OperatorTexts.Characteristic op.build op.lang L F := by
  let M := executableMachine (extendTyping s)
  refine ⟨⟨Finset (Word A),id,M.lang,M.accepts,M.correct⟩,?_,?_⟩
  · intro D Q hQ hD
    have he := word_soundness_and_coverage hD
      ((subAt_one_iff s Q).mp (hQ 1 (by decide) (by decide)))
    exact ⟨he.2,he.1⟩
  · intro L F hF
    exact hF

theorem cost_shift (c g T : ℕ) : c*g^5*T^3+1≤(c+1)*(g+T+1)^8 := by
  let B := g+T+1
  have hx : g≤B := by dsimp [B]; omega
  have hy : T≤B := by dsimp [B]; omega
  have hp : 1≤B^8 := Nat.one_le_pow _ _ (by dsimp [B]; omega)
  have hPow : c*g^5*T^3≤c*B^8 := by
    rw [Nat.mul_assoc,show 8=5+3 by decide,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _))
  change _≤(c+1)*B^8
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add hPow hp

theorem positive_operators [Nonempty S] (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) :
    ∃ op : Operator A, op.valid s h ∧ HasSamples op s f h := by
  by_cases hTwo : 2≤h
  · obtain ⟨Reg,bs,c,d,hData⟩ := two_hole_native_samples s hf hfh hTwo onto
    let op : Operator A :=
      ⟨OrdinaryCode A f,reducedCode bs Reg hf s none,codeLanguage,
        reducedCodeAccepts bs Reg hf s none,reducedCode_correct bs Reg hf s none⟩
    exact ⟨op,reducedCode_valid bs Reg hf s hfh hTwo none,⟨c,d,hData⟩⟩
  · have h1 : h=1 := by omega
    have f1 : f=1 := by omega
    subst h
    subst f
    have hF : RestrictedFibreCondition Set.univ s := hOK.resolve_left hTwo
    obtain ⟨op,hV,hOp⟩ := rec_op s
    obtain ⟨c,hData⟩ := OneHole.one_hole_native_samples s onto hF
    refine ⟨op,hV,c+1,8,?_⟩
    intro N _ G T e hAdm
    obtain ⟨F,hChar,hCost⟩ := hData G T e hAdm
    exact ⟨F,hOp _ _ hChar,hCost.trans (cost_shift c G.g T)⟩

theorem positive_all [Nonempty S] (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) :
    RepBound s f h ∧ CharBound s f h ∧ LockBound s f h ∧ ForceBound s f h := by
  obtain ⟨op,hV,c,d,hData⟩ := positive_operators s hf hfh onto hOK
  refine ⟨short_internal_classes s hf hfh onto hOK,⟨op,c,d,hData⟩,?_,?_⟩
  · refine ⟨op.H,OperatorTexts.hypothesis op.build op.lang op.accepts op.correct,op.lang,2*c,d,?_⟩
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
  · refine ⟨c,d,?_⟩
    intro N _ G T e hAdm
    obtain ⟨F,hChar,hCost⟩ := hData G T e hAdm
    exact ⟨F,hChar.1,hCost,fun Q hQ hF => OperatorTexts.forces_inclusion _ _ hV hChar hQ hF⟩

end P13.MainEvidence
