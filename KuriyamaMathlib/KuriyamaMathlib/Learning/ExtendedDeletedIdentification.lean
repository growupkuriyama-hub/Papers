import KuriyamaMathlib.Learning.ExtendedFiniteSoundness
import KuriyamaMathlib.Learning.ExtendedTheorem8Interface
import KuriyamaMathlib.Learning.ExtendedAtomOrder

/-! Finite deleted-language identification: full-data reset coverage
follows from the normalized guarded presentation. This is an internal
finite-family theorem, not the general external Theorem 8. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
open ExtendedExpr
variable {α : Type} [DecidableEq α]

theorem full_sample_factor_coverage (L : Set (Word α))
    (F : Finset (Word α)) (hF : (↑F : Set (Word α)) = L) :
    FactorsOf L ⊆ (↑(allSampleFactors F) : Set (Word α)) := by
  intro x hx
  obtain ⟨p,q,hpq⟩ := hx
  have hw : p++x++q ∈ F := by
    change p++x++q ∈ (↑F : Set (Word α))
    rw [hF]
    exact hpq
  by_cases he : x = []
  · subst x
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((sampleFactors_spec _ _).mpr
      ⟨he,p++x++q,hw,p,q,rfl⟩)

theorem queryRepresentative_of_global_min (L T : Set (Word α))
    (J : Set (Context α)) (lt : Context α → Context α → Prop)
    (hT : FactorsOf L ⊆ T) (c : Context α) (hc : c ∈ J)
    (hmin : ∀ d, contextQuotient L d = contextQuotient L c → ¬ lt d c) :
    c ∈ queryRepresentatives L J T lt := by
  refine ⟨hc,?_⟩
  intro d hd hlt he
  rw [quotientTest_full_of_covers L T hT d,
    quotientTest_full_of_covers L T hT c] at he
  exact hmin d he hlt

theorem uses_mono (Q Q' : Set (Context α)) (Γ : Set (ExtendedOp α))
    (h : Q ⊆ Q') (x : ExtendedExpr α) :
    uses Q Γ x → uses Q' Γ x := by
  induction x with
  | atom c => exact fun hc => h hc
  | inter x y ihx ihy | union x y ihx ihy | concat x y ihx ihy =>
    intro hx
    exact ⟨hx.1,ihx hx.2.1,ihy hx.2.2⟩
  | compl x ih | star x ih =>
    intro hx
    exact ⟨hx.1,ih hx.2⟩
  | empty | eps | letter => exact fun hx => hx

namespace BracketedDoubling
open Letter

theorem extended_deleted_full_reset_coverage
    (F : Finset (Word Letter)) (n r s b : Nat) (hn : 1 ≤ n)
    (hF : (↑F : Set (Word Letter)) = deletedLanguage (n+1))
    (Γ : Set (ExtendedOp Letter))
    (hinter : ExtendedOp.inter ∈ Γ) (hcompl : ExtendedOp.compl ∈ Γ)
    (hempty : ExtendedOp.empty ∈ Γ) (hconcat : ExtendedOp.concat ∈ Γ)
    (hletter : ExtendedOp.letter unaryOpen ∈ Γ)
    (hb : 8 ≤ b) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    deletedLanguage (n+1) ⊆ extendedGrammar (deletedLanguage (n+1))
      (ContextsOf (↑F)) F r s b Γ (atomPairOrder lt) := by
  obtain ⟨binaryFirst,horder,_⟩ := atomPairOrder_choose_case lt hirr htrans
  let L := deletedLanguage (n+1)
  let J := ContextsOf (↑F : Set (Word Letter))
  let E : Set (Word Letter) := ↑(allSampleFactors F)
  let T := extendedTestDomain E s r
  let Q := queryRepresentatives L J T (atomPairOrder lt)
  have hT : FactorsOf L ⊆ T :=
    (full_sample_factor_coverage L F hF).trans
      (extendedTestDomain_contains E s r (by omega))
  obtain ⟨d,hd,_,hcover⟩ := normalized_atom_cover binaryFirst (n+1) (by omega)
  have hroot : (([],[]) : Context Letter) ∈ J := by
    refine ⟨d,?_⟩
    change []++d++[] ∈ (↑F : Set (Word Letter))
    rw [hF]
    simpa using hd
  have hrootQ : (([],[]) : Context Letter) ∈ Q :=
    queryRepresentative_of_global_min L T J (atomPairOrder lt) hT _ hroot
      (fun c _ => emptyFrame_min lt c)
  have hnorm : ∀ A : MarkNT (n+1),
      normalizedFrame binaryFirst (n+1) (markLevel A) ∈ Q := by
    intro A
    apply queryRepresentative_of_global_min L T J (atomPairOrder lt) hT
    · obtain ⟨v,hv⟩ := hcover A
      have hv' : (normalizedFrame binaryFirst (n+1) (markLevel A)).1 ++ v ++
          (normalizedFrame binaryFirst (n+1) (markLevel A)).2 = d := hv
      refine ⟨v,?_⟩
      change (normalizedFrame binaryFirst (n+1) (markLevel A)).1 ++ v ++
          (normalizedFrame binaryFirst (n+1) (markLevel A)).2 ∈ (↑F : Set (Word Letter))
      rw [hF,hv']
      exact hd
    · exact normalizedFrame_min binaryFirst lt hirr horder _ _ (by omega) (markLevel_le A)
  have hlabels : ∀ A : MarkNT (n+1),
      sourceMarkedExpr binaryFirst n A ∈ labels Q Γ b := by
    intro A
    by_cases he : A = markedStart n
    · subst A
      rw [sourceMarkedExpr_start]
      exact atom_mem_labels Q Γ b _ hrootQ
    · simp only [sourceMarkedExpr,if_neg he]
      refine ⟨normalizedMarkedExpr_guard binaryFirst A,?_,
        (normalizedMarkedExpr_count binaryFirst A).trans hb⟩
      cases ha : A.2 <;>
        simp [normalizedMarkedExpr,ha,uses,hasUnaryExpr,allExpr,hinter,hcompl,
          hempty,hconcat,hletter,hnorm A]
  change L ⊆ grammarLanguage
    (ExtendedStageRules (labels Q Γ b) E (denote L) r s) {atom ([],[])}
  exact extended_stage_covers_presentation (markRules (n+1)) (markedStart n) L
    (sourceMarkedExpr binaryFirst n) (markRules_initial_language n)
    (sourceMarkedExpr_spp binaryFirst n hn) (sourceMarkedExpr_start binaryFirst n)
    (labels Q Γ b) E r s hlabels (markedRules_bounded_blocks _ r s hr hs)

theorem extended_deleted_stable_identifies
    (D : Nat → Finset (Word Letter)) (n r s b i : Nat) (hn : 1 ≤ n)
    (Γ : Set (ExtendedOp Letter))
    (hinter : ExtendedOp.inter ∈ Γ) (hcompl : ExtendedOp.compl ∈ Γ)
    (hempty : ExtendedOp.empty ∈ Γ) (hconcat : ExtendedOp.concat ∈ Γ)
    (hletter : ExtendedOp.letter unaryOpen ∈ Γ)
    (hb : 8 ≤ b) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w ∈ deletedLanguage (n+1), ∃ t, w ∈ D t)
    (hstable : ExtendedStabilizes D (deletedLanguage (n+1)) r s b i Γ (atomPairOrder lt)) :
    extendedRunLanguage D (deletedLanguage (n+1)) r s b Γ (atomPairOrder lt) i =
      deletedLanguage (n+1) ∧
    SoundPrefixedPoint
      (extendedRunRules D (deletedLanguage (n+1)) r s b Γ (atomPairOrder lt) i)
      {atom ([],[])} (denote (deletedLanguage (n+1))) := by
  obtain ⟨F,hF⟩ := deletedWords_finite (n+1)
  exact extended_finite_stable_correct D _ F hF r s b i Γ (atomPairOrder lt)
    hD hm hc (extended_deleted_full_reset_coverage F n r s b hn hF Γ
      hinter hcompl hempty hconcat hletter hb hr hs lt hirr htrans) hstable

theorem extended_deleted_identifies
    (D : Nat → Finset (Word Letter)) (n r s b : Nat) (hn : 1 ≤ n)
    (Γ : Set (ExtendedOp Letter))
    (hinter : ExtendedOp.inter ∈ Γ) (hcompl : ExtendedOp.compl ∈ Γ)
    (hempty : ExtendedOp.empty ∈ Γ) (hconcat : ExtendedOp.concat ∈ Γ)
    (hletter : ExtendedOp.letter unaryOpen ∈ Γ)
    (hb : 8 ≤ b) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (lt : Letter → Letter → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hD : ∀ t, (↑(D t) : Set (Word Letter)) ⊆ deletedLanguage (n+1))
    (hm : ∀ a b, a ≤ b → D a ⊆ D b)
    (hc : ∀ w ∈ deletedLanguage (n+1), ∃ t, w ∈ D t) :
    ∃ i, ExtendedStabilizes D (deletedLanguage (n+1)) r s b i Γ (atomPairOrder lt) ∧
      ∀ j ≥ i, extendedRunLanguage D (deletedLanguage (n+1)) r s b Γ (atomPairOrder lt) j =
        deletedLanguage (n+1) := by
  obtain ⟨i,hi⟩ := extended_deleted_run_stabilizes D (n+1) r s b Γ (atomPairOrder lt) hD hm hc
  have hcorrect := (extended_deleted_stable_identifies D n r s b i hn Γ hinter hcompl
    hempty hconcat hletter hb hr hs lt hirr htrans hD hm hc hi).1
  refine ⟨i,hi,?_⟩
  intro j hj
  unfold extendedRunLanguage at hcorrect ⊢
  rw [(hi j hj).2]
  exact hcorrect

end BracketedDoubling
end KuriyamaMathlib
