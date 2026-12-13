import P13.OneHoleCompletion
import P11.NullableCFGThickness

/-! The empty-word rules of an already binary CFG can be
eliminated before the one-hole sufficient argument. A nonempty
pattern has only positive realizations; the empty pattern is exact. -/
namespace P13.Completion
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.OneHole P13.Observation

variable {A S T : Type*} [Semigroup S] [Fintype S] [Semigroup T] [Fintype T]

theorem nullable_one_completion_bound (s : PosWord A →ₙ* S) (t : PosWord A →ₙ* T)
    (onto : Function.Surjective t) (C : Tests T) (hFC : RestrictedFibreCondition C t) :
    ∃ U : ℕ, ∀ {N : Type*} [Fintype N] [DecidableEq N] {G : NullableBinaryCFG N A}
      (_ : SubOne G.lang s) {τ : ℕ}, G.HasShort τ →
      ∀ pat : List (Atom A T), FamilyCovered C pat →
      (∃ w∈G.lang, Realizes t pat w) →
      let τ' := Fintype.card N*max 1 τ
      let q := 1+pat.length*(Fintype.card T+1)
      let h := Fintype.card N*q^2
      let H := (2*h+1)*τ'
      let P := (2*h+1+Fintype.card N)*τ'
      ∃ w∈G.lang, Realizes t pat w ∧
        w.length≤pat.length*(1+U*(H+1+(Fintype.card N^2*P^2)^(allImageRanks S).card)) := by
  obtain ⟨U,hU⟩ := exists_one_completion_bound s t onto C hFC
  refine ⟨U,?_⟩
  intro N _ _ G hSub τ hs pat hc hFeas
  obtain ⟨w,hw,hwR⟩ := hFeas
  by_cases hne : pat=[]
  · subst pat
    cases hwR
    exact ⟨1,hw,.nil,by simp⟩
  have hPos := hwR.positive hne
  have hw' : w∈G.positive.lang := NullableBinaryCFG.positive_lang_iff.mpr ⟨hw,hPos⟩
  obtain ⟨X,hX,p,hYield⟩ := hw
  letI : Nonempty N := ⟨X⟩
  let τ' := Fintype.card N*max 1 τ
  have hτ : 0<τ' := Nat.mul_pos Fintype.card_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  let hS : ShortChoice G.positive τ' := fun p =>
    let hh := NullableBinaryCFG.positive_hasShort hs p
    ⟨Classical.choose hh,Classical.choose_spec hh⟩
  obtain ⟨v,hv,hvr,hLen⟩ := hU (G:=G.positive) (NullableBinaryCFG.positive_wordSubst hSub)
    hS hτ pat hc ⟨w,hw',hwR⟩
  exact ⟨v,(NullableBinaryCFG.positive_lang_iff.mp hv).1,hvr,hLen⟩

end P13.Completion
