import P13.NativeReducedReplay
import P13.NativeOrdinaryCharacter

/-! The capped and uncapped reduced learners use the same finite
normalized sample of a sparse target. Bound its count by the smaller
of the annotated table and the entire bounded regular language. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext P13.Collect P13.Completion
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} {N : Type} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]
variable {f h τ U : ℕ} {s : PosWord A →ₙ* S} {G : CountedMCFG A N}

local instance reducedCharacterWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

def reducedRank (cap : Option ℕ) (K : Finset (Word A)) : ℕ :=
  cap.getD (maximumLength K)

def reducedCode (bs : List (Word A)) (Reg : RegularExpression A)
    (hf : 0<f) (s : PosWord A →ₙ* S) (cap : Option ℕ) (K : Finset (Word A)) :
    OrdinaryCode A f :=
  let B := inventory bs Reg (maximumLength K)
  ⟨B,(reduced B hf s K (reducedRank cap K),decide ((1 : Word A)∈K))⟩

def reducedCodeAccepts (bs : List (Word A)) (Reg : RegularExpression A)
    (hf : 0<f) (s : PosWord A →ₙ* S) (cap : Option ℕ)
    (K : Finset (Word A)) (w : Word A) : Bool :=
  reducedAccepts (inventory bs Reg (maximumLength K)) hf s K (reducedRank cap K) w

theorem reducedCode_correct (bs : List (Word A)) (Reg : RegularExpression A)
    (hf : 0<f) (s : PosWord A →ₙ* S) (cap : Option ℕ) (K : Finset (Word A)) (w : Word A) :
    reducedCodeAccepts bs Reg hf s cap K w=true ↔ w∈codeLanguage (reducedCode bs Reg hf s cap K) := by
  rw [reducedCodeAccepts,reducedAccepts_correct]
  change _ ↔ (_ ∨ w=1 ∧ decide ((1 : Word A)∈K)=true)
  simp only [decide_eq_true_eq,reducedCode]

theorem reducedCode_valid (bs : List (Word A)) (Reg : RegularExpression A)
    (hf : 0<f) (s : PosWord A →ₙ* S) (hfh : f≤h) (hTwo : 2≤h) (cap : Option ℕ) :
    OperatorTexts.Valid (reducedCode bs Reg hf s cap) codeLanguage {L | SubUpTo s L h} := by
  intro K L hL hK
  refine ⟨fun w hw => (reducedCode_correct bs Reg hf s cap K w).mp
    (reduced_covers _ hf s K _ hw),?_⟩
  intro w hw
  exact reduced_comparison_sound _ hf s K _ hL hfh hTwo hK
    ((reducedCode_correct bs Reg hf s cap K w).mpr hw)

variable [Fintype N]

noncomputable def normalizedEvidence (P : TargetNames s G τ U) (e : Bool) : Finset (Word A) :=
  (evidenceWithEmpty P e).image (normalize s)

theorem normalizedWitness_subset_evidence (P : TargetNames s G τ U) (e : Bool) :
    normalizedWitnessSet P⊆normalizedEvidence P e := by
  unfold normalizedWitnessSet normalizedEvidence
  exact Finset.image_subset_image (evidenceWithEmpty_subset P e)

theorem normalizedEvidence_empty (P : TargetNames s G τ U) :
    (1 : Word A)∈normalizedEvidence P true := by
  apply Finset.mem_image.mpr
  exact ⟨1,Finset.mem_insert_self ..,ReducedNames.word_one s⟩

theorem normalizedEvidence_target (hF : ∀ X, G.grammar.fan X≤f) (P : TargetNames s G τ U)
    (hGood : G.grammar.Good) (hL : SubTwo G.lang s) (e : Bool) :
    (normalizedEvidence P e : Set (Word A))⊆withEmpty G.lang e := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  cases e
  · exact .inl (normalizedWitnessSet_subset hF P hGood hL (Finset.mem_image.mpr ⟨v,hv,rfl⟩))
  · change v∈insert 1 (witnessSet P) at hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact .inr ⟨ReducedNames.word_one s,rfl⟩
    · exact .inl (normalizedWitnessSet_subset hF P hGood hL (Finset.mem_image.mpr ⟨v,hv,rfl⟩))

theorem reduced_characteristic_sparse (bs : List (Word A)) (Reg : RegularExpression A)
    (hReg : ∀ w : Word A, w.toList∈Reg.matches' → Fits bs w)
    (hMap : InNormalRange s {w | w.toList∈Reg.matches'})
    (hf : 0<f) (hfh : f≤h) (hTwo : 2≤h) (e : Bool) (cap : Option ℕ)
    (P : TargetNames s G τ U) (hAdm : Admitted s G τ f h)
    (hCap : ∀ r, cap=some r → G.RuleRankLE r)
    (hSparse : ∀ X (q : Shape A N G.grammar.fan X), q∈G.grammar.rules X → SparseRule q.template) :
    OperatorTexts.Characteristic (reducedCode bs Reg hf s cap) codeLanguage (withEmpty G.lang e)
      (normalizedEvidence (P.reduced hAdm.2.1 hfh hAdm.2.2.2.2.2 hTwo) e) := by
  let hp := hAdm.2.2.2.2.2
  let P' := P.reduced hAdm.2.1 hfh hp hTwo
  have h2 : SubTwo G.lang s := (subAt_two_iff s G.lang).mp (hp 2 (by decide) hTwo)
  refine ⟨normalizedEvidence_target hAdm.2.1 P' hAdm.1 h2 e,?_⟩
  intro K hKF hKL
  apply Set.Subset.antisymm ((reducedCode_valid bs Reg hf s hfh hTwo cap) K _
    (withEmpty_promised s e hp) hKL).2
  have hKW := (normalizedWitness_subset_evidence P' e).trans hKF
  have hRank : G.RuleRankLE (reducedRank cap K) := by
    cases cap with
    | none => exact reduced_rank_from_data P' hAdm.2.2.1 hAdm.2.2.2.2.1 hKW
    | some r => exact hCap r rfl
  have hInc := reduced_target_inclusion hf hAdm.2.1 P hAdm.1 hfh hp hTwo hSparse K bs Reg
    hReg hMap _ hRank hKW
  rintro w (hw|⟨rfl,he⟩)
  · exact .inl (hInc hw)
  · subst e
    exact .inr ⟨rfl,decide_eq_true (hKF (normalizedEvidence_empty P'))⟩

theorem normalizedEvidence_length (P : TargetNames s G τ U)
    (hT : ThicknessLE G.grammar G.start τ) {R : ℕ} (hR : G.RuleRankLE R)
    (e : Bool) {w : Word A} (hw : w∈normalizedEvidence P e) :
    w.length≤2*τ+max 1 R*U := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  rw [←(normalize_sound s v).length_eq]
  cases e
  · exact witnessSet_length P hT hR hv
  · change v∈insert 1 (witnessSet P) at hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · simp
    · exact witnessSet_length P hT hR hv

theorem normalizedEvidence_fixed_rank (P : TargetNames s G τ U)
    (hF : ∀ X, G.grammar.fan X≤f) {R : ℕ} (hR : G.RuleRankLE R) (e : Bool) :
    (normalizedEvidence P e).card≤ordinaryCountConstant S f R*G.g+1 :=
  Finset.card_image_le.trans ((evidenceWithEmpty_card P e).trans
    (Nat.add_le_add_right (witnessSet_linear P hF hR) 1))

theorem normalizedEvidence_growth (P : TargetNames s G τ U) (Reg : RegularExpression A)
    (hMap : InNormalRange s {w | w.toList∈Reg.matches'})
    (c k : ℕ) (hGrowth : ∀ n, ({w : Word A | w.length≤n ∧ w.toList∈Reg.matches'}).ncard≤c*(n+1)^k)
    (hT : ThicknessLE G.grammar G.start τ) {R : ℕ} (hR : G.RuleRankLE R) (e : Bool) :
    let F := normalizedEvidence P e
    let n := 2*τ+max 1 R*U
    F.card≤c*(n+1)^k ∧ (∑ w∈F,(w.length+1))≤c*(n+1)^(k+1) := by
  let F := normalizedEvidence P e
  let n := 2*τ+max 1 R*U
  let X := {w : Word A | w.length≤n ∧ w.toList∈Reg.matches'}
  have hSub : (F : Set (Word A))⊆X := by
    intro w hw
    refine ⟨normalizedEvidence_length P hT hR e hw,?_⟩
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    exact hMap _
  have hFin : X.Finite := (Set.toFinite (Set.univ : Set (ShortWord A n)) |>.image Subtype.val).subset
    (fun w hw => ⟨⟨w,hw.1⟩,Set.mem_univ _,rfl⟩)
  have hC := Set.ncard_le_ncard hSub hFin
  rw [Set.ncard_coe_Finset] at hC
  have hFinal := hC.trans (hGrowth n)
  refine ⟨hFinal,?_⟩
  calc
    _ ≤ ∑ _w∈F,(n+1) := Finset.sum_le_sum (fun w hw => Nat.add_le_add_right (hSub hw).1 1)
    _ = F.card*(n+1) := by simp
    _ ≤ _ := by rw [pow_succ,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hFinal

omit [Fintype A] [DecidableEq A] in
theorem target_rank_le_size (G : CountedMCFG A N) : G.RuleRankLE G.g := by
  classical
  intro X q hq
  let p : MCFG.FanOne.RuleId G.grammar := ⟨X,q⟩
  have hP := (G.exactRules p).mpr hq
  calc
    q.rank ≤ MCFG.FanOne.ruleCost p := by
      change q.rank≤1+q.rank+_+_
      omega
    _ ≤ ∑ t∈G.ruleTable, MCFG.FanOne.ruleCost t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP
    _ ≤ Fintype.card N+∑ t∈G.ruleTable, MCFG.FanOne.ruleCost t := Nat.le_add_left ..
    _ ≤ G.g := le_max_right ..

def reducedText (bs : List (Word A)) (Reg : RegularExpression A)
    (hf : 0<f) (s : PosWord A →ₙ* S) (cap : Option ℕ) : List (Word A)→OrdinaryCode A f :=
  OperatorTexts.hypothesis (reducedCode bs Reg hf s cap) codeLanguage
    (reducedCodeAccepts bs Reg hf s cap) (reducedCode_correct bs Reg hf s cap)

theorem reduced_locks_and_learns (bs : List (Word A)) (Reg : RegularExpression A)
    (hf : 0<f) (hfh : f≤h) (hTwo : 2≤h) (cap : Option ℕ)
    {L : Set (Word A)} {F : Finset (Word A)} (hL : SubUpTo s L h) (hNE : L.Nonempty)
    (hF : OperatorTexts.Characteristic (reducedCode bs Reg hf s cap) codeLanguage L F) :
    P11.TxtExOn (reducedText bs Reg hf s cap) codeLanguage L ∧
      (∀ Q : Set (Word A), SubUpTo s Q h → (F : Set (Word A))⊆Q → L⊆Q) ∧
      ∃ seq, P11.SemanticLock (reducedText bs Reg hf s cap) codeLanguage L seq ∧
        (seq.map (fun w => w.length+1)).sum≤2*(∑ w∈F,(w.length+1)) := by
  classical
  have hV := reducedCode_valid bs Reg hf s hfh hTwo cap
  have hEmpty : (∅ : Set (Word A))∈{L : Set (Word A) | SubUpTo s L h} := by
    intro d _ _ x y _ hs
    obtain ⟨E,hE,_⟩ := hs
    exact (show False from hE).elim
  obtain ⟨a,ha,_,hLock,hCost⟩ := OperatorTexts.cheapest_repeat (reducedCode bs Reg hf s cap)
    codeLanguage (reducedCodeAccepts bs Reg hf s cap) (reducedCode_correct bs Reg hf s cap)
    hV hEmpty hNE hF (fun w => w.length+1)
  refine ⟨OperatorTexts.identifies _ _ _ _ hV hL hF,
    fun Q hQ hG => OperatorTexts.forces_inclusion _ _ hV hF hQ hG, F.toList++[a],hLock,?_⟩
  rw [hCost]
  have hOne : a.length+1≤∑ w∈F,(w.length+1) :=
    Finset.single_le_sum (f:=fun (w : Word A) => w.length+1) (fun _ _ => Nat.zero_le _) ha
  omega

theorem reduced_sparse_samples (s : PosWord A →ₙ* S) (hf : 0<f) (hfh : f≤h)
    (hTwo : 2≤h) (onto : Function.Surjective s) :
    ∃ (Reg : RegularExpression A) (bs : List (Word A)) (c D growth k : ℕ),
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ r : ℕ) (e : Bool) (cap : Option ℕ),
        Admitted s G τ f h → G.RuleRankLE r →
        (∀ R, cap=some R → G.RuleRankLE R) →
        (∀ X (q : Shape A N G.grammar.fan X), q∈G.grammar.rules X → SparseRule q.template) →
        ∃ F : Finset (Word A),
          let n := 2*τ+max 1 r*(c*(G.g+τ+1)^D)
          OperatorTexts.Characteristic (reducedCode bs Reg hf s cap) codeLanguage (withEmpty G.lang e) F ∧
          (∀ w∈F, w.length≤n ∧ w.toList∈Reg.matches') ∧
          F.card≤min (ordinaryCountConstant S f r*G.g+1) (growth*(n+1)^k) ∧
          (∑ w∈F,(w.length+1))≤growth*(n+1)^(k+1) := by
  obtain ⟨Reg,bs,hR,hGrowth,_,hNorm⟩ := uniform_reduction_metered s 0
  have hMap : InNormalRange s {w | w.toList∈Reg.matches'} := by
    intro w
    have hv := (hNorm w).1
    rwa [normalizeMetered_fst] at hv
  obtain ⟨c,D,hP⟩ := targetNames_exists s hf hfh onto (.inl hTwo)
  refine ⟨Reg,bs,c,D,Nat.card (Skeleton A (blockLength A S) (Fintype.card A^blockLength A S)),
    Fintype.card A^blockLength A S,?_⟩
  intro N _ G τ r e cap hAdm hr hCap hSparse
  obtain ⟨P⟩ := hP G τ hAdm
  let P' := P.reduced hAdm.2.1 hfh hAdm.2.2.2.2.2 hTwo
  obtain ⟨hC,hCost⟩ := normalizedEvidence_growth P' Reg hMap _ _ hGrowth hAdm.2.2.2.2.1 hr e
  refine ⟨normalizedEvidence P' e, reduced_characteristic_sparse bs Reg hR hMap hf hfh hTwo e cap
    P hAdm hCap hSparse,?_,le_min (normalizedEvidence_fixed_rank P' hAdm.2.1 hr e) hC,hCost⟩
  intro w hw
  refine ⟨normalizedEvidence_length P' hAdm.2.2.2.2.1 hr e hw,?_⟩
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
  exact hMap _


end P13.MCFG.TupleLearning.NativeLearner
