import KuriyamaMathlib.Families.WeakFCPTransfer
import KuriyamaMathlib.Families.WeakFCPDiagonal
import KuriyamaMathlib.CFG.BoundedLists

/-! Reduce Paper 09's negative weak-FCP statement to the exact
remaining KY2017 category-shape lemma. The premise is a named
proposition, not an axiom, and is not yet proved. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

def KYCategoryWitness : Prop :=
  ∀ (N : Type) (_ : Fintype N) (R : MixedRules N Letter) (I : Set N),
    FiniteRulePresentation R → grammarLanguage R I=Lprime →
    ∃ B : N, ∃ bound : Nat,
      (∃ w∈LeastClosedLanguage R B, dollar∈w) ∧
      CategoryShape (LeastClosedLanguage R B) ∧
      (∀ C∈frames Lprime (LeastClosedLanguage R B), OldFrameShape C) ∧
      (∀ u∈V, ∀ z∈V0, ∀ i,
        u++diagWord i++z∈LeastClosedLanguage R B → i≤bound)

theorem restricted_finite {N : Type} [Fintype N] (R : MixedRules N Letter)
    (P : N → Prop) (hf : FiniteRulePresentation R) :
    FiniteRulePresentation (supportRules R P) := by
  classical
  letI : Fintype (SupportedNT P) := Fintype.ofFinite _
  obtain ⟨F,hF⟩ := hf
  apply finiteRulePresentation_of_rhs_bound _ (F.sup (fun p => p.2.length))
  intro A rhs hr
  have hm := (hF A.val (rhs.map supportErase)).mpr hr
  have hb := Finset.le_sup (f := fun p => p.2.length) hm
  simpa only [List.length_map] using hb

theorem weakFCP_not_typed_of_KY (hKY : KYCategoryWitness) (k : Nat) :
    Lplus ∉ LanguageClass indicatorObservation .weakFrame k := by
  classical
  rintro ⟨N,hN,R,I,τ,hf,hL,ht,hprop⟩
  letI : Fintype N := hN
  let P : N → Prop := fun A => τ A≠some true
  letI : Fintype (SupportedNT P) := Fintype.ofFinite _
  let R0 := supportRules R P
  let I0 := supportInitial I P
  have ht' : RuleFiberConsistent R indicator τ := ht
  have hL0 : grammarLanguage R0 I0=Lprime :=
    indicator_restricted_language R I τ ht' hL
  obtain ⟨B,bound,hd,hshape,hframes,hbound⟩ :=
    hKY (SupportedNT P) inferInstance R0 I0 (restricted_finite R P hf) hL0
  have hτ := (ruleFiberConsistent_iff_syntactic indicatorObservation R τ).mp ht
  have hdown : ∀ A rhs, R A rhs → P A → ∀ C, Sum.inl C ∈ rhs → P C :=
    absorbing_downward R indicator τ none (some true) indicatorMul
      indicator_absorb_left indicator_absorb_right hτ
  have he : LeastClosedLanguage R0 B=LeastClosedLanguage R B.val :=
    downward_yield R P hdown B
  obtain ⟨haccept,hreject⟩ :=
    category_eventual_diagonal_obstruction (LeastClosedLanguage R0 B)
      hshape hframes bound hbound
  rw [he] at haccept hreject hd
  obtain ⟨w,hw,hm⟩ := hd
  have htype : τ B.val=some false := by
    have hv : indicator w=τ B.val := leastClosed_typed R indicator τ ht' B.val hw
    have hn : w≠[] := by intro h; simp [h] at hm
    cases ht0 : τ B.val with
    | none =>
      rw [ht0] at hv
      simp [indicator,hn] at hv
    | some b =>
      cases b with
      | false => rfl
      | true => exact False.elim (B.property ht0)
  have hK : LeastClosedLanguage R B.val ⊆ fiber indicator (some false) := by
    rw [← htype]
    exact leastClosed_typed R indicator τ ht' B.val
  have hbad := dollar_obstruction_transfer (LeastClosedLanguage R B.val)
    hK ⟨w,hw,hm⟩ haccept hreject k
  have hp := hprop B.val
  change TypedFrameGenerated (grammarLanguage R I)
    (typedClosure (grammarLanguage R I) (LeastClosedLanguage R B.val)
      indicator (τ B.val)) indicator (τ B.val) k at hp
  rw [hL,htype] at hp
  exact hbad hp

end KuriyamaMathlib.WeakFCPWitness
