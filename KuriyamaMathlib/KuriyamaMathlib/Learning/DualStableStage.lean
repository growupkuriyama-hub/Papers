import KuriyamaMathlib.CFG.LeastSemantics
import KuriyamaMathlib.Learning.DualCandidates
import KuriyamaMathlib.Learning.SampleFactors

/-! The dual learner at a reset and after stabilization.  The reset
data can change with the stage.  All actual rules and initial labels
have nonempty context sets; ambient labels with empty context sets
are harmless and need not be assumed nonempty. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u z
variable {α : Type u} {M : Type z} {N : Type*}

theorem rhs_realizes_eventually_on_rhs
    (X : N → Set (Word α)) (E : Nat → Set (Word α))
    (hmono : Monotone E) (rhs : List (MixedSymbol N α))
    (hc : ∀ A, Sum.inl A ∈ rhs → ∀ w ∈ X A, ∃ t, w ∈ E t)
    (w : Word α) (hw : RhsRealizes X rhs w) (i : Nat) :
    ∃ t ≥ i, RhsRealizes (fun A => E t ∩ X A) rhs w := by
  induction rhs generalizing w with
  | nil => exact ⟨i,le_rfl,hw⟩
  | cons s rhs ih =>
    have hc' : ∀ A, Sum.inl A ∈ rhs → ∀ w ∈ X A, ∃ t, w ∈ E t :=
      fun A hA => hc A (List.mem_cons_of_mem _ hA)
    cases s with
    | inr a =>
      obtain ⟨v,he,hv⟩ := hw
      obtain ⟨t,ht,hh⟩ := ih hc' v hv
      exact ⟨t,ht,v,he,hh⟩
    | inl A =>
      obtain ⟨x,y,he,hx,hy⟩ := hw
      obtain ⟨t,ht⟩ := hc A (by simp) x hx
      obtain ⟨j,hj,hyy⟩ := ih hc' y hy
      let k := max t j
      have hm : ∀ B : N, E j ∩ X B ⊆ E k ∩ X B := by
        intro B v hv
        exact ⟨hmono (Nat.le_max_right t j) hv.1,hv.2⟩
      exact ⟨k,hj.trans (Nat.le_max_right t j),x,y,he,
        ⟨hmono (Nat.le_max_left t j) ht,hx⟩,rhsRealizes_mono hm hyy⟩

theorem rhsType_literal (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs [] = e)
    (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (τ : N → M) (w : Word α) :
    rhsType obs τ e mul (w.map Sum.inr) = obs w := by
  induction w with
  | nil => exact hnil.symm
  | cons a w ih =>
    change mul (obs [a]) (rhsType obs τ e mul (w.map Sum.inr)) = obs ([a]++w)
    rw [ih,happend]

theorem literal_realizes_unique (X : N → Set (Word α))
    (w v : Word α) (h : RhsRealizes X (w.map Sum.inr) v) : v=w := by
  induction w generalizing v with
  | nil => exact h
  | cons a w ih =>
    obtain ⟨y,rfl,hy⟩ := h
    rw [ih y hy]

theorem reset_dual_covers (D E L : Set (Word α)) (r k : Nat)
    (hk : 1 ≤ k) (hD : D ⊆ L)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y)) :
    D ⊆ grammarLanguage (DualStageRules D E L r k obs e mul)
      (dualStageInitial D E L k obs) := by
  classical
  intro w hw
  let c : Context α := ([],[])
  let A : DualLabel α M := ({c},obs w)
  have hc : c ∈ ContextsOf D := ⟨w,by simpa [c] using hw⟩
  have hA : dualLabelAllowed D k A := by
    refine ⟨⟨c,by simp [A]⟩,by simpa [A] using hk,?_⟩
    intro f hf
    have he : f=c := by simpa [A] using hf
    simpa [he] using hc
  have hcat : dualCategory L obs A = L ∩ fiber obs (obs w) := by
    ext v
    simp [dualCategory,A,c,exemplars]
  have hr : DualStageRules D E L r k obs e mul A (w.map Sum.inr) := by
    refine ⟨⟨hA,?_,?_,?_⟩,?_⟩
    · intro B hB
      obtain ⟨a,_,he⟩ := List.mem_map.mp hB
      cases he
    · exact (rhsType_literal obs e mul hnil happend Prod.snd w).symm
    · exact ⟨[],w,Nat.zero_le _,rfl,w,hw,[],[],by simp,trivial⟩
    · intro v hv
      have he := literal_realizes_unique _ w v hv
      subst v
      rw [hcat]
      exact ⟨hD hw,rfl⟩
  refine ⟨A,⟨hA,?_⟩,leastClosed_closed _ A ⟨_,hr,literal_rhs_realizes _ w⟩⟩
  rw [hcat]
  exact fun _ h => h.2.1

theorem sampleFactors_monotone [DecidableEq α] {D F : Finset (Word α)}
    (h : D ⊆ F) : allSampleFactors D ⊆ allSampleFactors F := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact Finset.mem_insert_self _ _
  · obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v,h hv,hx⟩)

theorem sampleFactors_exhaust [DecidableEq α] (D : Nat → Finset (Word α))
    (L : Set (Word α)) (hcover : ∀ w ∈ L, ∃ t, w ∈ D t) :
    ∀ x ∈ FactorsOf L, ∃ t, x ∈ allSampleFactors (D t) := by
  intro x hx
  obtain ⟨p,q,hq⟩ := hx
  obtain ⟨t,ht⟩ := hcover _ hq
  refine ⟨t,?_⟩
  by_cases he : x=[]
  · subst x
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((sampleFactors_spec _ _).mpr
      ⟨he,p++x++q,ht,p,q,rfl⟩)

theorem dual_stage_stable_sound [DecidableEq α]
    (D reset : Nat → Finset (Word α)) (L : Set (Word α))
    (r k i : Nat) (hk : 1 ≤ k)
    (obs : Word α → M) (e : M) (mul : M → M → M)
    (hnil : obs []=e) (happend : ∀ x y, obs (x++y)=mul (obs x) (obs y))
    (hD : ∀ t, (↑(D t) : Set (Word α)) ⊆ L)
    (hmono : ∀ a b, a ≤ b → D a ⊆ D b)
    (hcover : ∀ w ∈ L, ∃ t ≥ i+1, w ∈ D t)
    (hstableR : ∀ t ≥ i,
      DualStageRules (↑(reset t)) (↑(allSampleFactors (D t))) L r k obs e mul =
      DualStageRules (↑(reset i)) (↑(allSampleFactors (D i))) L r k obs e mul)
    (hstableI : ∀ t ≥ i,
      dualStageInitial (↑(reset t)) (↑(allSampleFactors (D t))) L k obs =
      dualStageInitial (↑(reset i)) (↑(allSampleFactors (D i))) L k obs)
    (hreset : ∀ t,
      ¬ ((↑(D (t+1)) : Set (Word α)) ⊆ grammarLanguage
        (DualStageRules (↑(reset t)) (↑(allSampleFactors (D t))) L r k obs e mul)
        (dualStageInitial (↑(reset t)) (↑(allSampleFactors (D t))) L k obs)) →
      reset (t+1)=D (t+1)) :
    grammarLanguage
      (DualStageRules (↑(reset i)) (↑(allSampleFactors (D i))) L r k obs e mul)
      (dualStageInitial (↑(reset i)) (↑(allSampleFactors (D i))) L k obs)=L ∧
    SoundPrefixedPoint
      (DualStageRules (↑(reset i)) (↑(allSampleFactors (D i))) L r k obs e mul)
      (dualStageInitial (↑(reset i)) (↑(allSampleFactors (D i))) L k obs)
      (dualCategory L obs) := by
  let E : Nat → Set (Word α) := fun t => ↑(allSampleFactors (D t))
  let R := fun t => DualStageRules (↑(reset t)) (E t) L r k obs e mul
  let I := fun t => dualStageInitial (↑(reset t)) (E t) L k obs
  let G := fun t => grammarLanguage (R t) (I t)
  have hm : Monotone E := fun a b hab => sampleFactors_monotone (hmono a b hab)
  have hex : ∀ w ∈ FactorsOf L, ∃ t, w ∈ E t :=
    sampleFactors_exhaust D L (fun w hw => by obtain ⟨t,_,ht⟩ := hcover w hw; exact ⟨t,ht⟩)
  have hG : ∀ t ≥ i, G t=G i := by
    intro t ht
    change grammarLanguage (R t) (I t)=grammarLanguage (R i) (I i)
    rw [show R t=R i from hstableR t ht,show I t=I i from hstableI t ht]
  have hcomplete : L ⊆ G i := by
    apply stable_reset_coverage L (fun t => ↑(D t)) G i hcover hG
    intro t ht
    have he := hreset t ht
    change (↑(D (t+1)) : Set (Word α)) ⊆ grammarLanguage (R (t+1)) (I (t+1))
    dsimp [R,I]
    rw [he]
    exact reset_dual_covers _ _ L r k hk (hD _) obs e mul hnil happend
  apply spp_of_target_tests (R i) (I i) L (dualCategory L obs) _ _ hcomplete
  · apply (closed_iff_rules _ _).mpr
    intro A rhs hr w hw
    have hc : ∀ B, Sum.inl B ∈ rhs → ∀ v ∈ dualCategory L obs B, ∃ t, v ∈ E t := by
      intro B hB v hv
      have hn : B.1.Nonempty := (hr.1.2.1 B hB).1
      obtain ⟨c,hc⟩ := hn
      exact hex v ⟨c.1,c.2,hv.1 c hc⟩
    obtain ⟨t,ht,hh⟩ := rhs_realizes_eventually_on_rhs (dualCategory L obs) E hm rhs hc w hw i
    have hrt : R t A rhs := by
      rw [show R t=R i from hstableR t ht]
      exact hr
    exact hrt.2 hh
  · intro A hA w hw
    obtain ⟨c,hc⟩ := hA.1.1
    obtain ⟨t,ht⟩ := hex w ⟨c.1,c.2,hw.1 c hc⟩
    let j := max t i
    have hAj : A ∈ I j := by
      rw [show I j=I i from hstableI j (Nat.le_max_right t i)]
      exact hA
    exact hAj.2 ⟨hm (Nat.le_max_left t i) ht,hw⟩

end KuriyamaMathlib
