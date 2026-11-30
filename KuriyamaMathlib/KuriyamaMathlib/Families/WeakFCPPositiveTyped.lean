import KuriyamaMathlib.Families.WeakFCPPositiveNullableClaim
import KuriyamaMathlib.Families.WeakFCPPositiveQFFrames
import KuriyamaMathlib.Families.WeakFCPPositiveBlockFrames
import KuriyamaMathlib.Families.WeakFCPPositiveExact
import KuriyamaMathlib.Families.WeakFCPCategoryShape

/-! Coarse fresh-identity observation and productive product refinement.
The admissible pairs are precisely those with a nonempty yield in
the corresponding fibre. This avoids imposing a frame condition
on unused empty categories. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter
open PositiveNT

def coarseEval (w : Word Letter) : Option Unit :=
  if w=[] then none else some ()

def coarseMul : Option Unit → Option Unit → Option Unit
  | none, x => x
  | some _, _ => some ()

theorem coarseEval_append (x y : Word Letter) :
    coarseEval (x++y)=coarseMul (coarseEval x) (coarseEval y) := by
  cases x <;> cases y <;> rfl

def coarseObservation : WordObservation Letter (Option Unit) :=
  ⟨coarseEval,none,coarseMul,rfl,coarseEval_append,by
    intro s
    cases s with
    | none => exact ⟨[],rfl⟩
    | some s => cases s; exact ⟨[a],rfl⟩⟩

def coarseFactor : Option Bool → Option Unit
  | none => none
  | some _ => some ()

def coarseRefinement : ObservationRefinement coarseObservation indicatorObservation :=
  ⟨coarseFactor,by intro w; cases w <;> rfl⟩

theorem coarse_none_fiber : fiber coarseEval none=({[]} : Set (Word Letter)) := by
  ext w
  cases w <;> simp [fiber,coarseEval]

theorem coarse_some_fiber : fiber coarseEval (some ())=nonemptyWords Letter := by
  ext w
  cases w <;> simp [fiber,coarseEval,nonemptyWords]

theorem positive_S1_not_nullable : []∉positiveYield S1 := by
  intro h
  rcases h with h | h
  · obtain ⟨v,hv,he⟩ := h
    have hn := congrArg List.length he
    simp [List.length_append] at hn
  · obtain ⟨v,hv,he⟩ := h
    have hn := congrArg List.length he
    simp [List.length_append] at hn

theorem positive_nonempty_closure (A : PositiveNT) :
    closure Lplus (nonemptyPart (positiveYield A)) ∩ nonemptyWords Letter =
      exemplars Lplus (↑(positiveFrames A) : Set (Context Letter)) ∩ nonemptyWords Letter := by
  cases A with
  | S1 =>
    apply weak_frame_nonemptyPart _ _ _ positive_S1_closure_identity
    rw [nonemptyPart_eq_of_not_nullable _ positive_S1_not_nullable]
  | S2 => exact weak_frame_nonemptyPart _ _ _ positive_S2_closure_identity S2_frames_nonempty
  | S3 => exact weak_frame_nonemptyPart _ _ _ positive_S3_closure_identity S3_frames_nonempty
  | Q => exact strong_frame_nonemptyPart _ _ _ positive_Q_frame_identity
  | F => exact strong_frame_nonemptyPart _ _ _ positive_F_frame_identity
  | H => exact strong_frame_nonemptyPart _ _ _ positive_H_frame_identity
  | E => exact strong_frame_nonemptyPart _ _ _ positive_E_frame_identity
  | C => exact strong_frame_nonemptyPart _ _ _ positive_C_frame_identity
  | J => exact strong_frame_nonemptyPart _ _ _ positive_J_frame_identity
  | T => exact strong_frame_nonemptyPart _ _ _ positive_T_frame_identity
  | U => exact strong_frame_nonemptyPart _ _ _ positive_U_frame_identity
  | S45 => exact strong_frame_nonemptyPart _ _ _ positive_S45_frame_identity

def coarseOK (A : PositiveNT) (s : Option Unit) : Prop :=
  ∃ w∈positiveYield A, coarseEval w=s

theorem coarseOK_yield (A : PositiveNT) (w : Word Letter)
    (h : w∈LeastClosedLanguage positiveRules A) : coarseOK A (coarseEval w) :=
  ⟨w,by rw [← positive_exact_yield]; exact h,rfl⟩

theorem positive_coarse_category (A : AllowedNT coarseOK) :
    TypedFrameGenerated Lplus
      (typedClosure Lplus (positiveYield A.val.1 ∩ fiber coarseEval A.val.2)
        coarseEval A.val.2) coarseEval A.val.2 2 := by
  cases hs : A.val.2 with
  | none =>
    obtain ⟨w,hw,ht⟩ := A.property
    have h0 : w∈fiber coarseEval none := ht.trans hs
    rw [coarse_none_fiber] at h0
    have he : w=[] := h0
    subst w
    refine ⟨∅,by simp,?_⟩
    simp only [hs,typedClosure,coarse_none_fiber]
    ext x
    constructor
    · intro hx
      exact ⟨by intro ctx hctx; simp at hctx,hx.2⟩
    · intro hx
      have hx' : x=[] := hx.2
      subst x
      exact ⟨subset_closure _ _ ⟨hw,by simp⟩,by simp⟩
  | some s =>
    cases s
    refine ⟨positiveFrames A.val.1,positiveFrames_card _,?_⟩
    rw [hs]
    change closure Lplus (positiveYield A.val.1 ∩ fiber coarseEval (some ())) ∩
      fiber coarseEval (some ()) = _
    rw [coarse_some_fiber]
    exact positive_nonempty_closure A.val.1

theorem weakFCP_coarse_typed :
    Lplus∈LanguageClass coarseObservation .weakFrame 2 := by
  classical
  letI : Fintype (AllowedNT coarseOK) := Fintype.ofFinite _
  refine ⟨AllowedNT coarseOK,inferInstance,
    allowedRules positiveRules coarseEval none coarseMul coarseOK,
    allowedInitial positiveInitial coarseOK,fun A => A.val.2,
    allowedRules_finite positiveRules coarseEval none coarseMul coarseOK positiveRules_finite,
    (allowed_language positiveRules positiveInitial coarseEval none coarseMul coarseOK
      rfl coarseEval_append coarseOK_yield).trans positive_grammar_language,
    allowedRules_typed positiveRules coarseEval none coarseMul coarseOK rfl coarseEval_append,?_⟩
  intro A
  change TypedFrameGenerated _ (typedClosure _ _ coarseEval A.val.2) coarseEval A.val.2 2
  rw [allowed_language positiveRules positiveInitial coarseEval none coarseMul coarseOK
    rfl coarseEval_append coarseOK_yield,positive_grammar_language,
    allowed_yield positiveRules coarseEval none coarseMul coarseOK rfl coarseEval_append coarseOK_yield,
    positive_exact_yield]
  exact positive_coarse_category A

theorem weakFCP_nonmonotone :
    Lplus∈LanguageClass coarseObservation .weakFrame 2 ∧
      ∀ k : Nat, Lplus∉LanguageClass indicatorObservation .weakFrame k :=
  ⟨weakFCP_coarse_typed,weakFCP_not_typed⟩


/-- A strong frame presentation is already closed. -/
theorem strong_exemplars_closed (Y : Set (Word Letter)) (C : Set (Context Letter))
    (h : exemplars Lplus C=Y) : closure Lplus Y=exemplars Lplus C := by
  apply Set.Subset.antisymm
  · intro x hx ctx hc
    apply hx ctx
    intro w hw
    exact (h.symm ▸ hw : w∈exemplars Lplus C) ctx hc
  · rw [h]
    exact subset_closure Lplus Y

theorem positive_all_closure_identity (A : PositiveNT) :
    closure Lplus (positiveYield A)=exemplars Lplus (↑(positiveFrames A) : Set (Context Letter)) := by
  cases A with
  | S1 => exact positive_S1_closure_identity
  | S2 => exact positive_S2_closure_identity
  | S3 => exact positive_S3_closure_identity
  | Q => exact strong_exemplars_closed _ _ positive_Q_frame_identity
  | F => exact strong_exemplars_closed _ _ positive_F_frame_identity
  | H => exact strong_exemplars_closed _ _ positive_H_frame_identity
  | E => exact strong_exemplars_closed _ _ positive_E_frame_identity
  | C => exact strong_exemplars_closed _ _ positive_C_frame_identity
  | J => exact strong_exemplars_closed _ _ positive_J_frame_identity
  | T => exact strong_exemplars_closed _ _ positive_T_frame_identity
  | U => exact strong_exemplars_closed _ _ positive_U_frame_identity
  | S45 => exact strong_exemplars_closed _ _ positive_S45_frame_identity

theorem weakFCP_untyped :
    Lplus∈LanguageClass (untypedObservation Letter) .weakFrame 2 := by
  refine ⟨PositiveNT,inferInstance,positiveRules,positiveInitial,fun _ => (),
    positiveRules_finite,positive_grammar_language,forget_rule_typed positiveRules,?_⟩
  intro A
  change TypedFrameGenerated (grammarLanguage positiveRules positiveInitial)
    (typedClosure (grammarLanguage positiveRules positiveInitial)
      (LeastClosedLanguage positiveRules A) forgetObservation ()) forgetObservation () 2
  rw [positive_grammar_language,positive_exact_yield]
  refine ⟨positiveFrames A,positiveFrames_card A,?_⟩
  simp only [typedClosure,forget_fiber,Set.inter_univ]
  exact positive_all_closure_identity A

theorem weakFCP_coarse_typed_of_ge_two (k : Nat) (hk : 2≤k) :
    Lplus∈LanguageClass coarseObservation .weakFrame k := by
  obtain ⟨N,hN,R,I,τ,hf,hL,ht,hp⟩ := weakFCP_coarse_typed
  refine ⟨N,hN,R,I,τ,hf,hL,ht,?_⟩
  intro A
  obtain ⟨C,hcard,he⟩ := hp A
  exact ⟨C,hcard.trans hk,he⟩

/-- All claims of prop:weak-not-preserved, including the untyped
endpoint and the explicit class noninclusion at each k >= 2. -/
theorem weakFCP_nonmonotone_full :
    Lplus∈LanguageClass (untypedObservation Letter) .weakFrame 2 ∧
    Lplus∈LanguageClass coarseObservation .weakFrame 2 ∧
    (∀ k : Nat, Lplus∉LanguageClass indicatorObservation .weakFrame k) ∧
    (∀ k : Nat, 2≤k →
      ¬ LanguageClass coarseObservation .weakFrame k ⊆
        LanguageClass indicatorObservation .weakFrame k) := by
  refine ⟨weakFCP_untyped,weakFCP_coarse_typed,weakFCP_not_typed,?_⟩
  intro k hk hsub
  exact weakFCP_not_typed k (hsub (weakFCP_coarse_typed_of_ge_two k hk))

end KuriyamaMathlib.WeakFCPWitness
