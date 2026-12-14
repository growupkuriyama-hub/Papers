import P13.AppendixLinearThickness
import P13.AppendixLinearEvidence
import P11.RetainedWordSize

/-! Proposition A.2: exact linear-factor family, and the lower
bound on arbitrary reduced BUNF descriptions. The latter counts
productions, not the summed right-hand-side sizes. -/
namespace P13.AppendixLinear
open P11 P11.FixedTyping P11.FixedTyping.NullableBinaryCFG
open P13.OriginalThickness
open scoped BigOperators

variable {A : Type*} [DecidableEq A]

theorem linear_factor_cost {a d : A} (hne : a≠d) {q k : ℕ} (hk : k≤q) :
    size a d q k*width (2^k) q ≤ 23*(∑ w∈evidenceWords a d (2^k) q,(w.length+1)) := by
  rw [evidence_cost hne]
  calc
    _ ≤ (23*(q+1))*width (2^k) q := Nat.mul_le_mul_right _ (linear_bound hne hk)
    _ ≤ _ := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

omit [DecidableEq A] in
theorem every_reduced_thickness {N : Type*} (G : GeneralCFG N A) (a d : A) (M q : ℕ)
    (hG : G.lang=family a d M q)
    (reduced : ∀ r : G.RuleName,∃ X∈G.initial,∃ w,Uses G r [.inr X] w)
    (T : ℕ) : RuleThickness G T ↔ width M q≤T := by
  have length_ok {X w} (hX : X∈G.initial) (hw : G.Parse [.inr X] w) : w.length=width M q := by
    have hh : FreeMonoid.ofList w∈G.lang := ⟨X,hX,w,hw,rfl⟩
    obtain ⟨j,hj,he⟩ := hG ▸ hh
    exact (congrArg FreeMonoid.length he).trans (word_length a d M q j hj)
  have hasRule : Nonempty G.RuleName := by
    have hW : FreeMonoid.ofList (targetWord a d M q 0) ∈ G.lang :=
      hG.symm ▸ (show FreeMonoid.ofList (targetWord a d M q 0)∈family a d M q from ⟨0,Nat.zero_le _,rfl⟩)
    obtain ⟨X,hX,w,hw,he⟩ := hW
    cases hw with
    | step hR _ _ => exact ⟨⟨_,hR⟩⟩
  constructor
  · intro h
    obtain ⟨r⟩ := hasRule
    obtain ⟨X,hX,w,hU,hL⟩ := h.2 r
    exact (length_ok hX hU.to_parse).symm.trans_le hL
  · intro h
    refine ⟨(show 0<width M q from Nat.succ_pos _).trans_le h,fun r => ?_⟩
    obtain ⟨X,hX,w,hW⟩ := reduced r
    exact ⟨X,hX,w,hW,(length_ok hX hW.to_parse).trans_le h⟩

local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

def oneType : PosWord A→ₙ* Unit where
  toFun _ := ()
  map_mul' _ _ := rfl

local instance : Fintype (WithOne Unit) :=
  inferInstanceAs (Fintype (Option Unit))

theorem bunf_size_lower {N : Type*} [Fintype N] [Fintype A] (R : RuleTable N A)
    {a d : A} (hne : a≠d) (M q : ℕ) (hR : R.raw.lang=family a d M q) :
    q+1≤2*Fintype.card N+4*Fintype.card R.raw.Production := by
  let t := extendTyping (oneType (A:=A))
  have hS : WordSubst R.raw.lang t := by
    apply wordSubst_extendTyping
    exact all_subsets_substitutable oneType hne M q (hR ▸ Set.Subset.rfl)
  obtain ⟨F,hF,hCard,_⟩ := characteristic_sample_word R.raw t hS
  have hev : F=evidenceWords a d M q := native_every_word oneType hne M q (hR ▸ hF)
  rw [hev,evidence_card hne] at hCard
  have ht : Fintype.card (WithOne Unit)=2 := by
    change Fintype.card (Option Unit)=2
    simp
  have hN : (initialSet (R.raw.refinement t)).card≤2*Fintype.card N := by
    calc
      _ ≤ Fintype.card (R.raw.TypedRetained t) := Finset.card_le_univ _
      _ ≤ Fintype.card N*Fintype.card (WithOne Unit) := refinement_label_count
      _ = _ := by rw [ht,Nat.mul_comm]
  have hP : Fintype.card (R.raw.refinement t).Production≤4*Fintype.card R.raw.Production := by
    apply refinement_rule_count.trans
    rw [ht,Nat.mul_comm]
    rfl
  exact hCard.trans (Nat.add_le_add hN hP)

end P13.AppendixLinear
