import P13.NativeTargetCost
import P13.OperatorTexts

/-! The actual finite ordinary learner has characteristic samples of
linear count and polynomial cost. The empty word uses one independent
datum; it does not participate in any positive tuple substitution. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext P13.Completion P13.Observation MCFG.FanOne
open P13.MCFG.TupleLearning.Candidates

variable {A S : Type*} [DecidableEq A] [Semigroup S] [DecidableEq S] {f h : ℕ}
local instance ordinaryCharacterWordEq : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

abbrev OrdinaryCode (A : Type*) [DecidableEq A] (f : ℕ) :=
  (B : Finset (Word A)) × (CountedMCFG A (Label B f) × Bool)

def withEmpty (L : Set (Word A)) (e : Bool) : Set (Word A) :=
  L∪{w | w=1 ∧ e=true}

def codeLanguage (H : OrdinaryCode A f) : Set (Word A) := withEmpty H.2.1.lang H.2.2

def ordinaryCode (hf : 0<f) (s : PosWord A →ₙ* S) (R : ℕ) (K : Finset (Word A)) :
    OrdinaryCode A f :=
  ⟨pool K,(ordinary hf s K R,decide ((1 : Word A)∈K))⟩

theorem ordinaryCode_correct (hf : 0<f) (s : PosWord A →ₙ* S) (R : ℕ) (K : Finset (Word A))
    (w : Word A) :
    ordinaryAccepts hf s K R w=true ↔ w∈codeLanguage (ordinaryCode hf s R K) := by
  rw [ordinaryAccepts_correct]
  change _ ↔ (_ ∨ w=1 ∧ decide ((1 : Word A)∈K)=true)
  simp only [decide_eq_true_eq,ordinaryCode]

theorem ordinaryCode_valid (hf : 0<f) (s : PosWord A →ₙ* S) (R : ℕ) (hfh : f≤h) :
    OperatorTexts.Valid (ordinaryCode hf s R) codeLanguage {L | SubUpTo s L h} := by
  intro K L hL hK
  refine ⟨fun w hw => (ordinaryCode_correct hf s R K w).mp (ordinary_covers hf s K R hw),?_⟩
  intro w hw
  exact ordinary_comparison_sound hf s K R hL hfh hK ((ordinaryCode_correct hf s R K w).mpr hw)

omit [DecidableEq A] [DecidableEq S] in
theorem withEmpty_context {L : Set (Word A)} (e : Bool) {d : ℕ} (hd : 0<d)
    (E : TupleContext A d) (x : Tuple A d) : E.accepts (withEmpty L e) x ↔ E.accepts L x := by
  have hp := total_positive hd x
  have hh := E.length_fill x
  change (E.fill x∈L ∨ E.fill x=1 ∧ e=true) ↔ E.fill x∈L
  refine ⟨?_,Or.inl⟩
  rintro (hX|⟨hX,_⟩)
  · exact hX
  · rw [hX,FreeMonoid.length_one] at hh
    omega

omit [DecidableEq A] [DecidableEq S] in
theorem withEmpty_promised (s : PosWord A →ₙ* S) {L : Set (Word A)} (e : Bool)
    (hL : SubUpTo s L h) : SubUpTo s (withEmpty L e) h := by
  intro d hd hdh x y ht hs
  obtain ⟨E,hX,hY⟩ := hs
  have he := hL d hd hdh ht ⟨E,(withEmpty_context e hd E x).mp hX,(withEmpty_context e hd E y).mp hY⟩
  refine ⟨ht,Set.ext fun F => ?_⟩
  exact (withEmpty_context e hd F x).trans ((accept_of_equiv he F).trans
    (withEmpty_context e hd F y).symm)

variable [Fintype A] [Fintype S] {N : Type} [Fintype N] {τ U : ℕ}
variable {s : PosWord A →ₙ* S} {G : CountedMCFG A N} (P : TargetNames s G τ U)

noncomputable def evidenceWithEmpty (e : Bool) : Finset (Word A) :=
  if e then insert 1 (witnessSet P) else witnessSet P

omit [DecidableEq S] [Fintype A] in
theorem evidenceWithEmpty_subset (e : Bool) : witnessSet P⊆evidenceWithEmpty P e := by
  cases e <;> simp [evidenceWithEmpty]

omit [DecidableEq S] [Fintype A] in
theorem evidenceWithEmpty_card (e : Bool) :
    (evidenceWithEmpty P e).card≤(witnessSet P).card+1 := by
  cases e
  · simp [evidenceWithEmpty]
  · exact Finset.card_insert_le ..

omit [DecidableEq S] [Fintype A] in
theorem evidenceWithEmpty_cost (e : Bool) :
    (∑ w∈evidenceWithEmpty P e,(w.length+1))≤(∑ w∈witnessSet P,(w.length+1))+1 := by
  cases e
  · simp [evidenceWithEmpty]
  · classical
    change (∑ w ∈ insert 1 (witnessSet P), (w.length+1))≤_
    by_cases h : (1 : Word A)∈witnessSet P
    · rw [Finset.insert_eq_of_mem h]
      omega
    · rw [Finset.sum_insert h,FreeMonoid.length_one]
      omega

theorem ordinary_characteristic (hf : 0<f) (hfh : f≤h) (e : Bool)
    (hAdm : Admitted s G τ f h) {R : ℕ} (hR : G.RuleRankLE R) :
    OperatorTexts.Characteristic (ordinaryCode hf s R) codeLanguage (withEmpty G.lang e)
      (evidenceWithEmpty P e) := by
  let F := witnessSet P
  have hF : (F : Set (Word A))⊆G.lang := witnessSet_subset P hAdm.2.1 hAdm.1
  have hp := withEmpty_promised s e hAdm.2.2.2.2.2
  refine ⟨?_,?_⟩
  · intro w hw
    change w∈evidenceWithEmpty P e at hw
    cases e
    · exact .inl (hF hw)
    · change w∈insert 1 F at hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl (hF hw)
  · intro K hKF hKL
    apply Set.Subset.antisymm ((ordinaryCode_valid hf s R hfh) K _ hp hKL).2
    have hPos := witnessSet_replays P ((evidenceWithEmpty_subset P e).trans hKF) hAdm.2.1 hf hAdm.1 hR
    rintro w (hw|⟨rfl,he⟩)
    · exact .inl (hPos hw)
    · subst e
      have hK : (1 : Word A)∈K := hKF (Finset.mem_insert_self ..)
      exact .inr ⟨rfl,decide_eq_true hK⟩

theorem ordinary_linear_samples (s : PosWord A →ₙ* S) (hf : 0<f) (hfh : f≤h)
    (onto : Function.Surjective s) (hOK : 2≤h ∨ RestrictedFibreCondition Set.univ s) (R : ℕ) :
    ∃ c D : ℕ, ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ) (e : Bool),
      Admitted s G τ f h → G.RuleRankLE R →
      ∃ F : Finset (Word A),
        OperatorTexts.Characteristic (ordinaryCode hf s R) codeLanguage (withEmpty G.lang e) F ∧
        F.card≤ordinaryCountConstant S f R*G.g+1 ∧
        (∑ w∈F,(w.length+1))≤ordinaryCountConstant S f R*G.g*
          (2*τ+max 1 R*(c*(G.g+τ+1)^D)+1)+1 := by
  obtain ⟨c,D,hP⟩ := targetNames_exists s hf hfh onto hOK
  refine ⟨c,D,?_⟩
  intro N _ G τ e hAdm hR
  obtain ⟨P⟩ := hP G τ hAdm
  exact ⟨evidenceWithEmpty P e,ordinary_characteristic P hf hfh e hAdm hR,
    (evidenceWithEmpty_card P e).trans (Nat.add_le_add_right (witnessSet_linear P hAdm.2.1 hR) 1),
    (evidenceWithEmpty_cost P e).trans (Nat.add_le_add_right
      (witnessSet_cost P hAdm.2.1 hAdm.2.2.2.2.1 hR) 1)⟩

def ordinaryText (hf : 0<f) (s : PosWord A →ₙ* S) (R : ℕ) : List (Word A)→OrdinaryCode A f :=
  OperatorTexts.hypothesis (ordinaryCode hf s R) codeLanguage
    (fun K w => ordinaryAccepts hf s K R w) (ordinaryCode_correct hf s R)

theorem ordinary_locks_and_learns (hf : 0<f) (hfh : f≤h) (e : Bool)
    (hAdm : Admitted s G τ f h) {R : ℕ} (hR : G.RuleRankLE R)
    (hNE : (withEmpty G.lang e).Nonempty) :
    let L := withEmpty G.lang e
    let F := evidenceWithEmpty P e
    P11.TxtExOn (ordinaryText hf s R) codeLanguage L ∧
      (∀ Q : Set (Word A), SubUpTo s Q h → (F : Set (Word A))⊆Q → L⊆Q) ∧
      ∃ seq, P11.SemanticLock (ordinaryText hf s R) codeLanguage L seq ∧
        (seq.map (fun w => w.length+1)).sum≤2*(∑ w∈F,(w.length+1)) := by
  classical
  let L := withEmpty G.lang e
  let F := evidenceWithEmpty P e
  let C := ordinary_characteristic P hf hfh e hAdm hR
  have hV := ordinaryCode_valid hf s R hfh
  have hp := withEmpty_promised s e hAdm.2.2.2.2.2
  have hEmpty : (∅ : Set (Word A))∈{L : Set (Word A) | SubUpTo s L h} := by
    intro d _ _ x y _ hs
    obtain ⟨E,hE,_⟩ := hs
    exact (show False from hE).elim
  have hC := OperatorTexts.cheapest_repeat (ordinaryCode hf s R) codeLanguage
    (fun K w => ordinaryAccepts hf s K R w) (ordinaryCode_correct hf s R)
    hV hEmpty hNE C (fun w => w.length+1)
  obtain ⟨a,ha,_,hLock,hCost⟩ := hC
  refine ⟨OperatorTexts.identifies _ _ _ _ hV hp C,
    fun Q hQ hF => OperatorTexts.forces_inclusion _ _ hV C hQ hF,
    F.toList++[a],hLock,?_⟩
  rw [hCost]
  have hOne : a.length+1≤∑ w∈F,(w.length+1) :=
    Finset.single_le_sum (f:=fun (w : Word A) => w.length+1) (fun _ _ => Nat.zero_le _) ha
  dsimp only [F] at hOne
  omega


end P13.MCFG.TupleLearning.NativeLearner
