import P13.FixedOperator26
import P13.ConservativeLearner
import P13.SecondHolePrice

/-! The two main statements in the form printed on 28 December 2026, for
good presentations. Theorem 2.7 is a dichotomy. Theorem 2.9 is an upper bound.
The one-word language of the empty word is a target. The learner is the
conservative one. Presentations with empty components are not covered here. -/
namespace P13.EditionDec28
open P11 P11.FixedTyping P11.FixedTyping.DirectWordRec P13.MainEvidence P13.Observation P13.TupleContext
open P13.MCFG.TupleLearning.NativeLearner P13.Completion P13.Lower P13.EditionDec26
open P13.OperatorTexts

variable {A S : Type} [Fintype A] [DecidableEq A] [Semigroup S] [Fintype S] [DecidableEq S]
local instance : DecidableEq (Word A) := wordListDecEq

/-- The targets with a good presentation, and the language of the empty word alone. -/
def Target (s : PosWord A →ₙ* S) (f h : ℕ) (L : Set (Word A)) : Prop :=
  L = {1} ∨ ∃ (N : Type) (_ : Fintype N) (G : CountedMCFG A N) (T : ℕ) (e : Bool),
    Admitted s G T f h ∧ withEmpty G.lang e = L

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem one_promised (s : PosWord A →ₙ* S) (h : ℕ) : SubUpTo s ({1} : Set (Word A)) h := by
  intro d hd _ x y _ hs
  obtain ⟨E,hE,_⟩ := hs
  exfalso
  have hE : E.fill x = 1 := hE
  have h0 : (x ⟨0,hd⟩).val = 1 := by
    have hl := congrArg FreeMonoid.toList hE
    have hz : ∀ w ∈ List.ofFn (fun i : Fin d => (x i).val *
        (if h : i.val < d-1 then (E.gaps ⟨i.val,h⟩).val else 1)), w = 1 := by
      simp only [fill,FreeMonoid.toList_mul,FreeMonoid.toList_prod,FreeMonoid.toList_one,
        List.append_eq_nil_iff,List.flatten_eq_nil_iff,List.mem_map] at hl
      intro w hw
      exact FreeMonoid.toList.injective (hl.1.2 _ ⟨w,hw,rfl⟩)
    have hm := hz _ (List.mem_ofFn.mpr ⟨⟨0,hd⟩,rfl⟩)
    have hm := congrArg FreeMonoid.toList hm
    rw [FreeMonoid.toList_mul] at hm
    exact FreeMonoid.toList.injective (List.append_eq_nil_iff.mp hm).1
  exact (x ⟨0,hd⟩).property h0

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem target_promised (s : PosWord A →ₙ* S) {f h : ℕ} {L : Set (Word A)}
    (hL : Target s f h L) : SubUpTo s L h := by
  rcases hL with rfl | ⟨N,_,G,T,e,hG,rfl⟩
  · exact one_promised s h
  · exact withEmpty_promised s e hG.2.2.2.2.2

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
/-- For the target consisting of the empty word, that word is a characteristic
sample of cost one. -/
theorem one_characteristic (op : Operator A) (s : PosWord A →ₙ* S) (h : ℕ) (hV : op.valid s h) :
    Characteristic op.build op.lang ({1} : Set (Word A)) {1} ∧ cost ({1} : Finset (Word A)) = 1 := by
  refine ⟨⟨by simp,fun K hK hKL => ?_⟩,by simp [cost]⟩
  have hh := hV K {1} (one_promised s h) hKL
  refine Set.Subset.antisymm hh.2 ?_
  rintro _ rfl
  exact hh.1 (hK (Finset.mem_singleton_self _))

/-- Theorem 2.7(a). One executable operator, fixed before the target, has
characteristic samples of polynomial cost for every target. -/
theorem evidence_upper [Nonempty S] [Encodable (Word A)]
    (I : MinimalIdeal S) (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (alphabet : List A) (all : ∀ a, a∈alphabet) (ok : 2≤h ∨ FibreCondition I s) :
    let op := fixedOperator s hf h alphabet
    op.valid s h ∧ HasSamples op s f h ∧
      Characteristic op.build op.lang ({1} : Set (Word A)) {1} ∧
      cost ({1} : Finset (Word A)) = 1 := by
  intro op
  have hh := (fixed_operator_iff I s hf hfh onto alphabet all).mpr ok
  exact ⟨hh.1,hh.2,one_characteristic op s h hh.1⟩

omit [DecidableEq A] [DecidableEq S] in
/-- Theorem 2.7(b). When the condition fails there are targets of fan-out one,
rank two and linear size and thickness, with one word of exponential length in
every characteristic sample of every successful operator and in every semantic
locking sequence of every successful learner. It is the only word of its type,
which is the remark after Theorem 2.9. -/
theorem evidence_lower [Encodable (Word A)] (I : MinimalIdeal S) (s : PosWord A →ₙ* S) {f h : ℕ}
    (hf : 0<f) (hfh : f≤h) (onto : Function.Surjective s)
    (bad : ¬(2≤h ∨ FibreCondition I s)) :
    ∃ b : ℕ, ∀ n>0, ∃ (G : CountedMCFG A (Unit⊕Fin (n+1))) (T : ℕ) (w : Word A),
      Target s f h G.lang ∧ Admitted s G T 1 1 ∧ G.RuleRankLE 2 ∧ G.g+T+1≤b*n ∧
      w∈G.lang ∧ 2^n≤w.length ∧
      (∀ v∈G.lang, extendTyping s v = extendTyping s w → v=w) ∧
      (∀ {H : Type} (op : Finset (Word A)→H) (lang : H→Set (Word A)),
        (∀ L, Target s f h L → ∃ F, Characteristic op lang L F) →
        ∀ F, Characteristic op lang G.lang F → w∈F) ∧
      (∀ {H : Type} (hyp : List (Word A)→H) (lang : H→Set (Word A)),
        (∀ L, Target s f h L → TxtExOn hyp lang L) →
        ∀ q, SemanticLock hyp lang G.lang q → w∈q) := by
  have h1 : h=1 := by
    by_contra hne
    exact bad (Or.inl (by omega))
  have f1 : f=1 := by omega
  subst h1
  subst f1
  obtain ⟨e,b,hFam⟩ := diagonal_required_word I s onto (fun hh => bad (Or.inr hh))
  have hT (L : Set (Word A)) (hL : RankTwoPresentation s L) : Target s 1 1 L := by
    obtain ⟨N,hN,G,T,hG,_,rfl⟩ := hL
    exact Or.inr ⟨N,hN,G,T,false,hG,by simp [withEmpty]⟩
  refine ⟨b,fun n hn => ?_⟩
  obtain ⟨G,T,w,hAdm,hR,hSize,hw,hType,hLen,hOnly,hOp,hLearn,_⟩ := hFam n hn
  refine ⟨G,T,w,hT _ ⟨_,inferInstance,G,T,hAdm,hR,rfl⟩,hAdm,hR,hSize,hw,hLen,?_,?_,?_⟩
  · intro v hv ht
    have hv1 : v≠1 := by
      rintro rfl
      rw [map_one,hType] at ht
      exact WithOne.one_ne_coe ht
    have hw1 : w≠1 := by
      rintro rfl
      rw [map_one] at hType
      exact WithOne.one_ne_coe hType
    have hsv : s ⟨v,hv1⟩ = e := by
      have := extendTyping_pos s ⟨v,hv1⟩
      exact WithOne.coe_inj.mp (this.symm.trans (ht.trans hType))
    have hsw : s ⟨w,hw1⟩ = e := by
      have := extendTyping_pos s ⟨w,hw1⟩
      exact WithOne.coe_inj.mp (this.symm.trans hType)
    have hOne : PositiveWordSubst G.lang s := fun h hs =>
      (subAt_one_iff s G.lang).mp (hAdm.2.2.2.2.2 1 (by decide) (by decide)) h hs
    exact hOnly ⟨v,hv1⟩ hsv (hOne (x := ⟨v,hv1⟩) (y := ⟨w,hw1⟩) (hsv.trans hsw.symm)
      ⟨1,1,by simpa using hv,by simpa using hw⟩)
  · intro H op lang hAll F hF
    have hh := hOp (setOp op) lang (fun L hL => by
      obtain ⟨Q,hQ⟩ := hAll L (hT L hL)
      exact ⟨Q,(char_sample_iff op lang).mp hQ⟩) F ((char_sample_iff op lang).mp hF)
    exact hh
  · intro H hyp lang hAll q hq
    exact hLearn hyp lang (fun L hL => hAll L (hT L hL)) q hq

/-- Theorem 2.9 as printed: an upper bound under the condition. -/
theorem completion_upper (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) {f h : ℕ} (hf : 0<f) (hfh : f≤h)
    (ok : 2≤h ∨ FibreCondition I s) :
    PolynomialCompletion s s (Transient.singleTypes S) f h :=
  (Transient.short_completions I s onto hf hfh).2.1.mp ok

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
/-- Section 3.5 and Corollary 3.12: the conservative learner of the fixed
operator identifies every target, and after a characteristic sample has
appeared its grammar changes at most once more. No quantitative condition is needed
for a target that has a characteristic sample. -/
theorem conservative_identifies (op : Operator A) (s : PosWord A →ₙ* S) {f h : ℕ}
    (hV : op.valid s h) {L : Set (Word A)} (hL : Target s f h L) {F : Finset (Word A)}
    (hF : Characteristic op.build op.lang L F) :
    TxtExOn (Conservative.learner op.build op.lang (op.build ∅)) op.lang L ∧
      ∀ t, IsText L t → ∀ n m, F⊆(textPrefix t n).toFinset → n<m →
        Conservative.learner op.build op.lang (op.build ∅) (textPrefix t (n+1)) ≠
          Conservative.learner op.build op.lang (op.build ∅) (textPrefix t n) →
        Conservative.learner op.build op.lang (op.build ∅) (textPrefix t (m+1)) =
          Conservative.learner op.build op.lang (op.build ∅) (textPrefix t m) := by
  have hEmpty : (∅ : Set (Word A))∈{L : Set (Word A) | SubUpTo s L h} := by
    intro d _ _ x y _ hs
    obtain ⟨E,hE,_⟩ := hs
    exact (show False from hE).elim
  have h0 := operator_empty_language op.build op.lang hV hEmpty
  refine ⟨Conservative.identifies _ _ _ hV h0 (target_promised s hL) hF,?_⟩
  intro t ht n m hS hnm hne
  exact Conservative.at_most_one_change _ _ _ hF ht hS hnm hne

end P13.EditionDec28
