import P13.OneHoleCompletion
import P13.OriginalRuleThickness
import P11.GeneralPositiveThickness

/-! The one-hole upper implication with the original CFG parameter
T_G, not an annotated or normalized thickness assumption. The
word-only normalizations preserve all positive realizations. -/
namespace P13.Completion
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.OriginalThickness
open P13.OneHole P13.Observation

variable {A S T : Type*} [Semigroup S] [Fintype S] [Semigroup T] [Fintype T]

theorem general_one_completion_bound [Fintype A] [DecidableEq A]
    (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ U : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] (G : GeneralCFG N A)
      (_ : SubOne G.lang s) {τ : ℕ}, RuleThickness G τ →
      ∀ pat : List (Atom A T), FamilyCovered C pat →
      (∃ w∈G.lang, Realizes t pat w) →
      let B := 8*G.presentationSize
      let q := 1+pat.length*(Fintype.card T+1)
      let h := B*q^2
      let H := (2*h+1)*τ
      let P := (2*h+1+B)*τ
      ∃ w∈G.lang, Realizes t pat w ∧
        w.length ≤ pat.length*(1+U*(H+1+(B^2*P^2)^(allImageRanks S).card)) := by
  classical
  obtain ⟨U,hU⟩ := exists_one_completion_bound s t onto C hFC
  refine ⟨U,?_⟩
  intro N _ _ G hSub τ hT pat hc hFeas
  obtain ⟨w,hw,hR⟩ := hFeas
  by_cases hne : pat=[]
  · subst pat
    cases hR
    exact ⟨1,hw,.nil,by simp⟩
  let H := G.binary.retained.positive
  have hHL := G.retained_positive_lang
  have hPos := hR.positive hne
  have hw' : w∈H.lang := hHL.symm ▸ ⟨hw,hPos⟩
  have hSub' : SubOne H.lang s := G.binary.retained.positive_wordSubst
    (G.binary.retained_lang.symm ▸ G.binary_lang.symm ▸ hSub)
  letI : Fintype G.binary.Retained := Fintype.ofFinite _
  let V := Fintype.card G.binary.Retained
  let B := 8*G.presentationSize
  let hS : ShortChoice H τ := chooseShort (retained_positive_rule_thickness hT)
  obtain ⟨v,hv,hvr,hLen⟩ := hU (G:=H) hSub' hS hT.1 pat hc ⟨w,hw',hR⟩
  let q := 1+pat.length*(Fintype.card T+1)
  let h := B*q^2
  let h' := V*q^2
  let P := (2*h+1+B)*τ
  let P' := (2*h'+1+V)*τ
  have hV : V ≤ B := (P11.FixedTyping.NullableBinaryCFG.retained_table_counts G.binaryTable).1.trans G.binary_size_bound
  have hLe : h' ≤ h := Nat.mul_le_mul_right _ hV
  have hH : (2*h'+1)*τ ≤ (2*h+1)*τ := Nat.mul_le_mul_right _ (by omega)
  have hP : P' ≤ P := Nat.mul_le_mul_right _ (by omega)
  have hPower : (V^2*P'^2)^(allImageRanks S).card ≤ (B^2*P^2)^(allImageRanks S).card :=
    Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hV _) (Nat.pow_le_pow_left hP _)) _
  rw [hHL] at hv
  exact ⟨v,hv.1,hvr,hLen.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hH 1) hPower)) 1))⟩

end P13.Completion
