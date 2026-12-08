import P10.CharacteristicBound
import Mathlib.Tactic.Ring

namespace P10
open scoped BigOperators

noncomputable def RTG.grammarSize {S : Signature.{0}} {Q : Type}
    [Finite S.Symbol] [Finite Q] (g : RTG S Q) : Nat :=
  ∑ z : g.Rules, (1+S.arity z.val.2.1)

theorem RTG.ruleCount_le_grammarSize {S : Signature.{0}} {Q : Type}
    [Finite S.Symbol] [Finite Q] (g : RTG S Q) :
    g.ruleCount ≤ g.grammarSize := by
  have h : (∑ _ : g.Rules, 1) ≤ ∑ z : g.Rules, (1 + S.arity z.val.2.1) :=
    Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  simpa [RTG.ruleCount,RTG.grammarSize,Nat.card_eq_fintype_card] using h

theorem RTG.states_le_ruleCount {S : Signature.{0}} {Q : Type}
    [Finite S.Symbol] [Fintype Q] (g : RTG S Q) (hp : ∀ q, g.productive q) :
    Fintype.card Q ≤ g.ruleCount := by
  classical
  have hr (q : Q) : ∃ z : g.Rules, z.val.1 = q := by
    obtain ⟨t,ht⟩ := hp q
    cases ht with
    | node h _ => exact ⟨⟨(_,⟨_,_⟩),h⟩,rfl⟩
  choose f hf using hr
  have hf' : Function.Injective f := fun x y he => (hf x).symm.trans
    ((congrArg (fun z : g.Rules => z.val.1) he).trans (hf y))
  simpa [RTG.ruleCount,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf'

theorem RTG.linear_characteristic {S : Signature.{0}} {Q G : Type}
    [Fintype S.Symbol] [Fintype Q] [Fintype G] [Group G]
    (g : RTG S Q) (a : Algebra S G) (w : WordObserver a) (hw : w.Linear)
    (r κ : Nat) (hκ : ZeroProductBound G κ)
    (hp : ∀ q, g.productive q) (hrank : ∀ q f cs, g.rule q f cs → S.arity f ≤ r)
    (hsub : HSubstitutable a g.lang) :
    let μ := (g.realizedPairs a).card
    let θ := g.ordinaryThickness
    ∃ K : Finset (Term S), CharSample (Reconstruction.output a) id g.lang (K : Set (Term S)) ∧
      (∑ t ∈ K, t.nodes) ≤ (μ+g.ruleCount*Fintype.card G^r)*μ*
        (1+r*θ+r*(κ-1)*μ*(1+(r-1)*θ)) := by
  intro μ θ
  let m := g.refine a (fun _ => True)
  let N := Fintype.card m.TrimState
  let P' := m.trim.ruleCount
  have hN : N ≤ μ := g.trim_refine_state_count a
  have hP : P' ≤ g.ruleCount * Fintype.card G ^ r :=
    m.trim_ruleCount_le.trans (g.refine_ruleCount_le a (fun _ => True) r hrank)
  obtain ⟨K,hK,_,hsize,_⟩ := g.characteristic_sample_bound a r hrank hsub
  refine ⟨K,hK,hsize.trans ?_⟩
  have ht := g.typedThickness_linear_group_bound a w hw r κ hp hrank hκ
  have hc : 1+r*g.typedThickness a ≤ 1+r*θ+r*(κ-1)*μ*(1+(r-1)*θ) := by
    calc
      _ ≤ 1+r*(θ+(κ-1)*μ*(1+(r-1)*θ)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
      _ = _ := by ring
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hN hP) hN) hc

theorem RTG.linear_characteristic_cubic {S : Signature.{0}} {Q G : Type}
    [Fintype S.Symbol] [Fintype Q] [Fintype G] [Group G]
    (g : RTG S Q) (a : Algebra S G) (w : WordObserver a) (hw : w.Linear)
    (r κ : Nat) (hκ : ZeroProductBound G κ)
    (hp : ∀ q, g.productive q) (hrank : ∀ q f cs, g.rule q f cs → S.arity f ≤ r)
    (hsub : HSubstitutable a g.lang) :
    let q := Fintype.card G
    let C := (q+q^r)*q*((1+r)+r*(κ-1)*q*(1+r))
    ∃ K : Finset (Term S), CharSample (Reconstruction.output a) id g.lang (K : Set (Term S)) ∧
      (∑ t ∈ K, t.nodes) ≤ C * g.grammarSize^3 * (g.ordinaryThickness+1) := by
  intro q C
  let μ := (g.realizedPairs a).card
  let θ := g.ordinaryThickness
  let s := g.grammarSize
  obtain ⟨K,hK,hbound⟩ := g.linear_characteristic a w hw r κ hκ hp hrank hsub
  refine ⟨K,hK,hbound.trans ?_⟩
  have hm : Fintype.card Q ≤ s := (g.states_le_ruleCount hp).trans g.ruleCount_le_grammarSize
  have hμ : μ ≤ s*q := (g.realizedPairs_card_le a).trans (Nat.mul_le_mul_right q hm)
  have hsum : μ+g.ruleCount*q^r ≤ s*(q+q^r) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add hμ (Nat.mul_le_mul_right _ g.ruleCount_le_grammarSize)
  change (μ+g.ruleCount*q^r)*μ*(1+r*θ+r*(κ-1)*μ*(1+(r-1)*θ)) ≤ C*s^3*(θ+1)
  by_cases hs0 : s=0
  · have he : μ+g.ruleCount*q^r = 0 := by simpa [hs0] using hsum
    simp [hs0,he]
  · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hbase : 1+r*θ ≤ (1+r)*(θ+1) := by simp [Nat.mul_add,Nat.add_mul]; omega
    have hlayer : 1+(r-1)*θ ≤ (1+r)*(θ+1) :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _).trans hbase
    have hscaled : (1+r)*(θ+1) ≤ (1+r)*s*(θ+1) := by
      apply Nat.mul_le_mul_right
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (1+r) hs
    have hlast : 1+r*θ+r*(κ-1)*μ*(1+(r-1)*θ) ≤
        ((1+r)+r*(κ-1)*q*(1+r))*s*(θ+1) := by
      calc
        _ ≤ (1+r)*s*(θ+1)+r*(κ-1)*(s*q)*((1+r)*(θ+1)) :=
          Nat.add_le_add (hbase.trans hscaled)
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ hμ) hlayer)
        _ = _ := by ring
    calc
      _ ≤ (s*(q+q^r))*(s*q)*(((1+r)+r*(κ-1)*q*(1+r))*s*(θ+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hsum hμ) hlast
      _ = _ := by dsimp only [C]; ring

end P10
