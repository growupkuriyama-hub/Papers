import P13.NativeUnrestrictedData
import P13.NativeOrdinaryCharacter
import P13.NativeReducedCharacter

/-! The effective rank ceiling of the uncapped ordinary learner is
implied by the very same literal rule-test witnesses used by the paper. -/
namespace P13.NativeUnrestrictedOperator

open P11.FixedTyping P13.Collect P13.TupleContext
open P13.MCFG.TupleLearning
open P13.MCFG.TupleLearning.Candidates
open P13.MCFG.TupleLearning.NativeLearner
variable {A S : Type} [DecidableEq A] [Fintype A] [Semigroup S] [DecidableEq S] [Fintype S]
variable {f h : ℕ}

local instance : DecidableEq (Word A) :=
  fun u v => decidable_of_iff (u.toList=v.toList) FreeMonoid.toList.injective.eq_iff

omit [Fintype A] [Fintype S] in
theorem ordinary_rank_ceiling (s : PosWord A →ₙ* S) (K : Finset (Word A))
    {r : ℕ} {src : Fin r → Fin f} {dst : Fin f} (p : Operation A r src dst)
    (nm : RuleNames (A:=A) (src:=src) (dst:=dst))
    (hm : nm ∈ namesTable (pool K) s id K p) :
    r ≤ K.sup FreeMonoid.length := by
  obtain ⟨_,_,_,E,_,_,_,hx,hy⟩ := (names_exact (pool K) s id K p nm.1 nm.2).mp hm
  exact (candidate_budget p nm.2 E nm.1 id (fun _ => rfl) (K : Set (Word A))
    (fun _ hw => Finset.le_sup (f:=FreeMonoid.length) hw) hx hy).1

omit [Fintype A] [Fintype S] in
theorem ordinary_catalogue_exact (s : PosWord A →ₙ* S) (K : Finset (Word A)) (a : Case A f) :
    a ∈ catalogue (pool K) s id K (ordinarySource K) (K.sup FreeMonoid.length) ↔
      a.2.2.2.1.val.body ∈ ordinarySource K a.1 a.2.1 a.2.2.1 ∧
      a.2.2.2.2 ∈ namesTable (pool K) s id K a.2.2.2.1 := by
  constructor
  · intro h
    exact (catalogue_sound (pool K) s id K _ _ a h).2
  · rcases a with ⟨r,src,dst,p,nm⟩
    rintro ⟨hp,hm⟩
    exact catalogue_complete (pool K) s id K _ _ (ordinary_rank_ceiling s K p nm hm) p hp nm hm

def uncappedCode (hf : 0<f) (s : PosWord A →ₙ* S) (alphabet : List A)
    (K : Finset (Word A)) : OrdinaryCode A f :=
  let K' := NativeUnrestrictedData.data s alphabet K
  ordinaryCode hf s (K'.sup FreeMonoid.length) K'

def uncappedAccepts (hf : 0<f) (s : PosWord A →ₙ* S) (alphabet : List A)
    (K : Finset (Word A)) (w : Word A) : Bool :=
  let K' := NativeUnrestrictedData.data s alphabet K
  ordinaryAccepts hf s K' (K'.sup FreeMonoid.length) w

theorem uncappedAccepts_exact (hf : 0<f) (s : PosWord A →ₙ* S) (alphabet : List A)
    (K : Finset (Word A)) (w : Word A) :
    uncappedAccepts hf s alphabet K w = true ↔ w ∈ codeLanguage (uncappedCode hf s alphabet K) :=
  ordinaryCode_correct hf s _ _ w

theorem uncappedCode_valid (hf : 0<f) (s : PosWord A →ₙ* S) (alphabet : List A)
    (all : ∀ a, a ∈ alphabet) (hfh : f ≤ h) (hTwo : 2 ≤ h) :
    OperatorTexts.Valid (uncappedCode hf s alphabet) codeLanguage {L | SubUpTo s L h} := by
  intro K L hl hk
  let K' := NativeUnrestrictedData.data s alphabet K
  have h2 : SubTwo L s := by
    intro _ _ _ _ hx hy hw
    exact (subAt_two_iff s L).mp (hl 2 (by decide) hTwo) hx hy hw
  have hK' : (K' : Set (Word A)) ⊆ L := by
    intro w hw
    rcases (NativeUnrestrictedData.data_exact s alphabet all K w).mp hw with h | h
    · exact hk h
    · have he : w ∈ L ↔ normalize s w ∈ L := by
        simpa using ((normalize_sound s w).dist L h2) 1 1
      exact he.mpr (hk h)
  have h := ordinaryCode_valid hf s (K'.sup FreeMonoid.length) hfh K' L hl hK'
  exact ⟨fun w hw => h.1 ((NativeUnrestrictedData.data_exact s alphabet all K w).mpr (.inl hw)),
    h.2⟩

/-- The uncapped operator may use a different finite cap on each prefix.
Once the old witnesses are present, any cap at least the required rank
has the same characteristic-sample guarantee. The cap lower bound is
provided here by one sufficiently long old witness. -/
theorem uncappedCode_characteristic (hf : 0<f) (s : PosWord A →ₙ* S)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (hTwo : 2 ≤ h)
    {L : Set (Word A)} (hL : SubUpTo s L h) {F : Finset (Word A)} (R : ℕ)
    (hLen : R ≤ F.sup FreeMonoid.length)
    (hF : ∀ c, R ≤ c → OperatorTexts.Characteristic (ordinaryCode hf s c) codeLanguage L F) :
    OperatorTexts.Characteristic (uncappedCode hf s alphabet) codeLanguage L (F.image (normalize s)) := by
  have h2 : SubTwo L s := by
    intro _ _ _ _ hx hy hw
    exact (subAt_two_iff s L).mp (hL 2 (by decide) hTwo) hx hy hw
  have equiv (w : Word A) : w ∈ L ↔ normalize s w ∈ L := by
    simpa using ((normalize_sound s w).dist L h2) 1 1
  refine ⟨?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact (equiv v).mp ((hF R le_rfl).1 hv)
  · intro K hObs hK
    let K' := NativeUnrestrictedData.data s alphabet K
    have hFsub : F ⊆ K' := fun w hw =>
      (NativeUnrestrictedData.data_exact s alphabet all K w).mpr
        (.inr (hObs (Finset.mem_image.mpr ⟨w,hw,rfl⟩)))
    have hCap : R ≤ K'.sup FreeMonoid.length := hLen.trans (Finset.sup_mono hFsub)
    have hK' : (K' : Set (Word A)) ⊆ L := by
      intro w hw
      rcases (NativeUnrestrictedData.data_exact s alphabet all K w).mp hw with h | h
      · exact hK h
      · exact (equiv w).mpr (hK h)
    exact (hF _ hCap).2 _ hFsub hK'


open P13.MCFG P13.Completion P13.Lower

theorem uncapped_target_characteristic {N : Type} [Fintype N] {G : CountedMCFG A N}
    {τ U : ℕ} {s : PosWord A →ₙ* S} (P : TargetNames s G τ U)
    (hf : 0<f) (hfh : f ≤ h) (hTwo : 2 ≤ h)
    (alphabet : List A) (all : ∀ a, a ∈ alphabet) (e : Bool)
    (hAdm : Admitted s G τ f h) :
    OperatorTexts.Characteristic (uncappedCode hf s alphabet) codeLanguage (withEmpty G.lang e)
      (normalizedEvidence P e) := by
  have hL := withEmpty_promised s e hAdm.2.2.2.2.2
  have h2 : SubTwo (withEmpty G.lang e) s := by
    intro _ _ _ _ hx hy hw
    exact (subAt_two_iff s _).mp (hL 2 (by decide) hTwo) hx hy hw
  have normMem (w : Word A) : w ∈ withEmpty G.lang e ↔ normalize s w ∈ withEmpty G.lang e := by
    simpa using ((normalize_sound s w).dist _ h2) 1 1
  refine ⟨?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact (normMem v).mp ((ordinary_characteristic P hf hfh e hAdm (target_rank_le_size G)).1 hv)
  · intro K hObs hK
    let K' := NativeUnrestrictedData.data s alphabet K
    have hFsub : evidenceWithEmpty P e ⊆ K' := fun w hw =>
      (NativeUnrestrictedData.data_exact s alphabet all K w).mpr
        (.inr (hObs (Finset.mem_image.mpr ⟨w,hw,rfl⟩)))
    have hCap : G.RuleRankLE (K'.sup FreeMonoid.length) :=
      reduced_rank_from_data P hAdm.2.2.1 hAdm.2.2.2.2.1
        ((normalizedWitness_subset_evidence P e).trans hObs |>.trans
          (fun w hw => (NativeUnrestrictedData.data_exact s alphabet all K w).mpr (.inl hw)))
    have hK' : (K' : Set (Word A)) ⊆ withEmpty G.lang e := by
      intro w hw
      rcases (NativeUnrestrictedData.data_exact s alphabet all K w).mp hw with h | h
      · exact hK h
      · exact (normMem w).mpr (hK h)
    exact (ordinary_characteristic P hf hfh e hAdm hCap).2 _ hFsub hK'

/-- Arbitrary-rank characteristic samples for the actual unrestricted
enlargement and all witnessed ordinary rule tests. The constants of the
normal-form growth bound do not depend on target rule rank. -/
theorem uncapped_reduced_samples (s : PosWord A →ₙ* S) (onto : Function.Surjective s)
    (hf : 0<f) (hfh : f ≤ h) (hTwo : 2 ≤ h) (alphabet : List A) (all : ∀ a, a ∈ alphabet) :
    ∃ (Reg : RegularExpression A) (C D growth k : ℕ),
      ∀ {N : Type} [Fintype N] (G : CountedMCFG A N) (τ : ℕ) (e : Bool),
        Admitted s G τ f h →
        ∃ F : Finset (Word A),
          let n := 2*τ + max 1 G.g * (C*(G.g+τ+1)^D)
          OperatorTexts.Characteristic (uncappedCode hf s alphabet) codeLanguage (withEmpty G.lang e) F ∧
          (∀ w ∈ F, w.toList ∈ Reg.matches' ∧ w.length ≤ n) ∧
          F.card ≤ growth*(n+1)^k ∧ (∑ w∈F, (w.length+1)) ≤ growth*(n+1)^(k+1) := by
  obtain ⟨C,D,hNames⟩ := targetNames_exists s hf hfh onto (.inl hTwo)
  obtain ⟨Reg,hGrowth,hNorm⟩ := normalize_sharp_growth s
  refine ⟨Reg,C,D,Nat.card (Skeleton A (blockLength A S) (Fintype.card A^(blockLength A S))),
    Fintype.card A^(blockLength A S),?_⟩
  intro N _ G τ e hAdm
  obtain ⟨P⟩ := hNames G τ hAdm
  let F := normalizedEvidence P e
  have hR := target_rank_le_size G
  have hMap : InNormalRange s {w | w.toList ∈ Reg.matches'} := fun w => (hNorm w).1
  obtain ⟨hc,hCost⟩ := normalizedEvidence_growth P Reg hMap _ _ hGrowth hAdm.2.2.2.2.1 hR e
  refine ⟨F,uncapped_target_characteristic P hf hfh hTwo alphabet all e hAdm,?_,hc,hCost⟩
  intro w hw
  refine ⟨?_,normalizedEvidence_length P hAdm.2.2.2.2.1 hR e hw⟩
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
  exact (hNorm v).1

end P13.NativeUnrestrictedOperator
