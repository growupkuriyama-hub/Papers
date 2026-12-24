import P13.BinaryPresentation
import P13.TransientWords
import P13.MinimalLocalPeriod
import P13.MainEvidenceBoundary
import P13.QuantitativeForms
import P13.DiagonalEvidenceNecessity
import P13.NativeOrdinaryReverse

/-! Printed forms of the remaining statements that changed between the
editions of 19 and 24 December 2026: excess of a rule, soundness and
membership for the word operator, one learner for all hole bounds,
and the two closing corollaries of Section 7. -/
namespace P13.EditionDec24
open P11 P11.FixedTyping P13.MCFG P13.TupleContext P13.Observation P13.OriginalThickness
open P13.Completion P13.Lower P13.MCFG.TupleLearning P13.MCFG.TupleLearning.NativeLearner
open P13.MCFG.TupleLearning.NativeLearner.Metered P13.MainEvidence
open P13.MCFG.TupleLearning.Candidates

/-- Lemma 2.4(b): the excess is nonnegative, and the letters of a rule
and its least length are at most the rule thickness. -/
theorem rule_least_length {A N : Type*} {G : Grammar A N} (P : ShortPlan G) {start : N} {T : ℕ}
    (hT : ThicknessLE G start T) {X : N} (r : Shape A N G.fan X) (hr : r∈G.rules X) :
    P.τ X≤P.ruleWeight r ∧ letters (List.ofFn r.template.body).flatten≤P.ruleWeight r ∧
      P.ruleWeight r≤T := by
  refine ⟨?_,Nat.le_add_right _ _,P.ruleWeight_le_thickness hT r hr⟩
  have h := P.least X (P.resetChildren r hr)
  rwa [P.resetChildren_weight] at h

variable {A : Type} {S : Type} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]
local instance editionWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

omit [Fintype S] in
theorem word_language (s : PosWord A →ₙ* S) (K : Finset (Word A)) :
    codeLanguage (ordinaryCode (f:=1) (by decide) s 2 K)={w | WordOperator.Generates s K w} :=
  Set.ext fun w => (WordOperator.word_iff_native (R:=2) le_rfl w).symm

omit [Fintype S] in
/-- Lemma 3.2(b) for the word operator, at every hole bound. -/
theorem word_operator_sound (s : PosWord A →ₙ* S) {h : ℕ} (hh : 0<h) {L : Set (Word A)}
    (hL : SubUpTo s L h) {K : Finset (Word A)} (hK : (K : Set (Word A))⊆L) :
    (K : Set (Word A))⊆{w | WordOperator.Generates s K w} ∧
      {w | WordOperator.Generates s K w}⊆L := by
  rw [←word_language]
  exact ordinaryCode_valid (f:=1) (by decide) s 2 hh K L hL hK

omit [Fintype S] in
/-- Proposition 3.3 for the word operator: one metered membership test,
the case of fan-out one and cap two of the tuple procedure. -/
theorem word_operator_membership (s : PosWord A →ₙ* S) (K : List (Word A)) (w : Word A) :
    ((ordinaryRun s K (f:=1) (by decide) 2 w).value=true ↔
      WordOperator.Generates s K.toFinset w) ∧
    (ordinaryRun s K (f:=1) (by decide) 2 w).steps≤ordinaryRuntime 1 2 (mass K) w.length := by
  refine ⟨?_,ordinaryRun_steps s K (by decide) 2 w⟩
  rw [ordinaryRun_correct,ordinaryCode_correct,word_language]
  exact Iff.rfl

/-- Proposition 3.4 for the tuple operator without a rank cap: the
witnesses of a target of any rank are a characteristic sample. -/
theorem uncapped_characteristic {N : Type} [Fintype N] {s : PosWord A →ₙ* S} {G : CountedMCFG A N}
    {f h τ U R : ℕ} (P : TargetNames s G τ U) (hf : 0<f) (hfh : f≤h) (e : Bool)
    (hAdm : Admitted s G τ f h) (hR : G.RuleRankLE R) {K : Finset (Word A)}
    (hF : evidenceWithEmpty P e⊆K) (hK : (K : Set (Word A))⊆withEmpty G.lang e) :
    {w | (∃ r, PrintedPositive hf s K r w) ∨ (w=1 ∧ (1 : Word A)∈K)}=withEmpty G.lang e := by
  have hp := withEmpty_promised s e hAdm.2.2.2.2.2
  ext w
  constructor
  · intro hw
    exact ((ordinaryCode_valid hf s _ hfh) K _ hp hK).2
      ((ordinaryCode_correct hf s _ K w).mp ((ordinary_printed_uncapped_iff hf s K w).mpr hw))
  · intro hw
    have hR' : G.RuleRankLE (max 1 R) := fun X r hr => (hR X r hr).trans (le_max_right _ _)
    rw [←(ordinary_characteristic P hf hfh e hAdm hR').2 K hF hK] at hw
    rcases (ordinary_printed_accepts_iff hf s K (le_max_left _ _) w).mp
      ((ordinaryCode_correct hf s _ K w).mpr hw) with h|h
    · exact .inl ⟨_,h⟩
    · exact .inr h

/-- Corollary 7.6 for CFGs: one learner, chosen before the hole bound
and the target, whose hypotheses are the grammars of the word operator. -/
theorem one_word_learner (s : PosWord A →ₙ* S) (onto : Function.Surjective s) :
    (∀ K, codeLanguage (ordinaryCode (f:=1) (by decide) s 2 K)={w | WordOperator.Generates s K w}) ∧
    ∀ h : ℕ, 0<h → (2≤h ∨ RestrictedFibreCondition Set.univ s) →
      ∃ c D : ℕ, ∀ {N : Type} [Fintype N] [DecidableEq N] (G : GeneralCFG N A) (init : N) (T : ℕ),
        G.initial={init} → RuleThickness G T → (G.lang\{1}).Nonempty → SubUpTo s G.lang h →
        TxtExOn (ordinaryText (f:=1) (by decide) s 2) codeLanguage G.lang ∧
        ∃ seq, SemanticLock (ordinaryText (f:=1) (by decide) s 2) codeLanguage G.lang seq ∧
          seqCost seq≤c*(G.presentationSize+T+1)^D := by
  refine ⟨word_language s,?_⟩
  intro h hh hOK
  obtain ⟨c,D,hSample⟩ := BinaryPresentation.one_word_operator s onto hh hOK
  refine ⟨2*c,D,?_⟩
  intro N _ _ G init T hInit hT hPos hSub
  obtain ⟨F,hF,hChar,_,hCost⟩ := hSample G init T hInit hT hPos hSub
  have hC : OperatorTexts.Characteristic (ordinaryCode (f:=1) (by decide) s 2) codeLanguage G.lang F :=
    ⟨hF,fun K hFK hK => (word_language s K).trans (hChar K hFK hK)⟩
  have hV := ordinaryCode_valid (f:=1) (by decide) s 2 hh
  have hEmpty : (∅ : Set (Word A))∈{L : Set (Word A) | SubUpTo s L h} := by
    intro d _ _ x y _ hs
    obtain ⟨E,hE,_⟩ := hs
    exact (show False from hE).elim
  obtain ⟨a,ha,_,hLock,hS⟩ := OperatorTexts.cheapest_repeat (ordinaryCode (f:=1) (by decide) s 2)
    codeLanguage (fun K w => ordinaryAccepts (f:=1) (by decide) s K 2 w)
    (ordinaryCode_correct (by decide) s 2) hV hEmpty (hPos.mono Set.diff_subset) hC
    (fun w => w.length+1)
  refine ⟨OperatorTexts.identifies _ _ _ _ hV hSub hC,F.toList++[a],hLock,?_⟩
  change (List.map (fun w => w.length+1) (F.toList++[a])).sum≤_
  rw [hS]
  have hOne : a.length+1≤∑ w∈F,(w.length+1) := Finset.single_le_sum
    (f:=fun w : Word A => w.length+1) (fun _ _ => Nat.zero_le _) ha
  have he : 2*c*(G.presentationSize+T+1)^D=2*(c*(G.presentationSize+T+1)^D) := Nat.mul_assoc _ _ _
  omega

omit [Fintype A] [Fintype S] in
/-- The learner of Corollary 7.6 updates within the checked budget of
the prefix read. -/
theorem word_learner_update (s : PosWord A →ₙ* S) (ds : List (Word A)) (x : Word A) :
    let q := fun K w => ordinaryRun s K (f:=1) (by decide) 2 w
    (OperatorTexts.Metered.update q (OperatorTexts.Metered.run q ds) x).steps≤
      ordinaryRuntime 1 2 (mass ds) x.length+6+mass ds*(x.length+2) :=
  OperatorTexts.Metered.ordinary_prefix_bound s (by decide) 2 ds x

/-- Corollary 7.5, two holes: the reduction of Theorem 5.1 serves
every word, with a quadratic step count. -/
theorem reduction_two_holes (s : PosWord A →ₙ* S) {h : ℕ} (hh : 2≤h) :
    ∃ (R : RegularExpression A) (bases : List (Word A)) (r : Word A → Word A×ℕ) (c : ℕ),
      (∀ w : Word A, w.toList∈R.matches' → Collect.Fits bases w) ∧
      ∀ w, (r w).1.toList∈R.matches' ∧ (r w).1.length=w.length ∧ ClassEquiv h s s w (r w).1 ∧
        (r w).2≤c*(w.length+1)^2 := by
  obtain ⟨R,bases,hB,_,_,hr⟩ := Collect.uniform_reduction_metered s 0
  let k := Fintype.card A^blockLength A S
  let C := Collect.stepConstant (blockLength A S) k 0
  refine ⟨R,bases,Collect.normalizeMetered s 0,C+7+12*k+2,hB,?_⟩
  intro w
  obtain ⟨h1,h2,h3⟩ := hr w
  refine ⟨h1,h2.length_eq.symm,⟨h2.length_eq,h2.type_eq,h2.type_eq,fun L hL =>
    h2.dist L ((subAt_two_iff s L).mp (hL 2 (by decide) hh))⟩,h3.trans ?_⟩
  · change w.length*(w.length+C)+7*w.length+12*k+2≤(C+7+12*k+2)*(w.length+1)^2
    let m := w.length
    have he : (C+7+12*k+2)*(m+1)^2=
        m*(m+C)+7*m+12*k+2+(C*m^2+8*m^2+12*k*m^2+C*m+C+11*m+7+24*k*m) := by ring
    change m*(m+C)+7*m+12*k+2≤(C+7+12*k+2)*(m+1)^2
    rw [he]
    exact Nat.le_add_right _ _

omit [DecidableEq A] [DecidableEq S] in
/-- Corollary 7.5, one hole: the identity map lands in a fixed bounded
regular language on all words of transient type. -/
theorem reduction_one_hole (I : MinimalIdeal S) (s : PosWord A →ₙ* S) (hF : FibreCondition I s) :
    ∃ (c b : ℕ) (E : RegularExpression A),
      (∀ w : Word A, w.toList∈E.matches' ↔ BoundedShape c b w) ∧
      ∀ w : PosWord A, s w∉I.carrier →
        w.val.toList∈E.matches' ∧ ClassEquiv 1 s s w.val w.val := by
  obtain ⟨c,b,E,hE,hw⟩ := Transient.transient_words_bounded I s hF
  exact ⟨c,b,E,hE,fun w h => ⟨hw w h,ClassEquiv.refl _ _ _ _⟩⟩

omit [Fintype A] [DecidableEq A] [DecidableEq S] in
/-- Corollaries 7.5 and 7.6, failure at one hole: exponential growth,
and rank-two targets of linear size and thickness with one word of
exponential length that no successful operator or learner can avoid.
That it is the only sentence of its type is part of
`independent_observation_failure`. -/
theorem unavoidable_word [Finite A] [Encodable (Word A)] (I : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (bad : ¬FibreCondition I s) :
    (∃ d>0, ∀ n>0, 2^n≤(Transient.transientClasses I 1 s (d*n)).ncard) ∧
    ∃ (e : S) (b : ℕ), ∀ n>0,
      ∃ (G : CountedMCFG A (Unit⊕Fin (n+1))) (τ : ℕ) (w : Word A),
        Admitted s G τ 1 1 ∧ G.RuleRankLE 2 ∧ G.g+τ+1≤b*n ∧
        w∈G.lang ∧ extendTyping s w=(e : WithOne S) ∧ 2^n≤w.length ∧
        (∀ {H : Type} (op : Set (Word A)→H) (lang : H→Set (Word A)),
          (∀ L, RankTwoPresentation s L → ∃ Q, CharSample op lang L Q) →
          ∀ P, CharSample op lang G.lang P → w∈P) ∧
        (∀ {H : Type} (op : List (Word A)→H) (lang : H→Set (Word A)),
          (∀ L, RankTwoPresentation s L → TxtExOn op lang L) →
          ∀ P, SemanticLock op lang G.lang P → w∈P) := by
  refine ⟨Transient.transient_classes_one_exp I s bad,?_⟩
  obtain ⟨e,b,hFam⟩ := diagonal_required_word I s onto bad
  refine ⟨e,b,fun n hn => ?_⟩
  obtain ⟨G,τ,w,h1,h2,h3,h4,h5,h6,_,h8,h9,_⟩ := hFam n hn
  exact ⟨G,τ,w,h1,h2,h3,h4,h5,h6,h8,h9⟩

end P13.EditionDec24
