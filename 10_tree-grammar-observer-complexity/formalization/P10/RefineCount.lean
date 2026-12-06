import P10.SampleConstruction
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

namespace P10

noncomputable instance RTG.rulesFintype {S : Signature.{0}} {Q : Type}
    [Finite S.Symbol] [Finite Q] (g : RTG S Q) : Fintype g.Rules := by
  classical
  letI : Fintype S.Symbol := Fintype.ofFinite _
  letI : Fintype Q := Fintype.ofFinite _
  exact Fintype.ofFinite _

theorem RTG.trim_ruleCount_le {S : Signature.{0}} {Q : Type}
    [Finite Q] [Finite S.Symbol] (g : RTG S Q) :
    g.trim.ruleCount ≤ g.ruleCount := by
  let m (z : g.trim.Rules) : g.Rules :=
    ⟨(z.val.1.val,⟨z.val.2.1,fun i => (z.val.2.2 i).val⟩),z.property⟩
  have hInj : Function.Injective m := by
    rintro ⟨⟨q,⟨f,ps⟩⟩,hr⟩ ⟨⟨q',⟨f',ps'⟩⟩,hr'⟩ he
    have hh := congrArg Subtype.val he
    change (q.val, (⟨f,fun i => (ps i).val⟩ : Σ f : S.Symbol, Fin (S.arity f) → Q)) =
      (q'.val,⟨f',fun i => (ps' i).val⟩) at hh
    have hq : q=q' := Subtype.ext (congrArg Prod.fst hh)
    have hs := congrArg Prod.snd hh
    have hf : f=f' := congrArg Sigma.fst hs
    subst f'
    have hh' := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    have hps : ps = ps' := funext fun i => Subtype.ext (congrFun hh' i)
    subst q'
    subst ps'
    rfl
  exact Finite.card_le_of_injective m hInj

theorem RTG.refine_ruleCount_le {S : Signature.{0}} {Q A : Type}
    [Finite S.Symbol] [Finite Q] [Fintype A] (g : RTG S Q) (a : Algebra S A)
    (F : A → Prop) (r : Nat)
    (hrank : ∀ q f cs, g.rule q f cs → S.arity f ≤ r) :
    (g.refine a F).ruleCount ≤ g.ruleCount * Fintype.card A ^ r := by
  classical
  let k := g.refine a F
  let m (z : k.Rules) : g.Rules × (Fin r → A) :=
    (⟨(z.val.1.1,⟨z.val.2.1,fun i => (z.val.2.2 i).1⟩),z.property.1⟩,
      fun i => if h : i.val < S.arity z.val.2.1 then (z.val.2.2 ⟨i.val,h⟩).2 else z.val.1.2)
  have hInj : Function.Injective m := by
    rintro ⟨⟨q,⟨f,ps⟩⟩,hr⟩ ⟨⟨q',⟨f',ps'⟩⟩,hr'⟩ he
    have hh := congrArg Subtype.val (congrArg Prod.fst he)
    change (q.1, (⟨f,fun i => (ps i).1⟩ : Σ f : S.Symbol, Fin (S.arity f) → Q)) =
      (q'.1,⟨f',fun i => (ps' i).1⟩) at hh
    have hq := congrArg Prod.fst hh
    have hs := congrArg Prod.snd hh
    have hf : f=f' := congrArg Sigma.fst hs
    subst f'
    have hstates := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
    have hvalues := congrArg Prod.snd he
    have hr'k : S.arity f ≤ r := hrank _ _ _ hr.1
    have hp : ps=ps' := by
      funext i
      have hi : i.val < r := i.isLt.trans_le hr'k
      have hv := congrFun hvalues ⟨i.val,hi⟩
      apply Prod.ext (congrFun hstates i)
      simpa only [m,dif_pos i.isLt] using hv
    subst ps'
    have hq' : q=q' := Prod.ext hq (hr.2.symm.trans hr'.2)
    subst q'
    rfl
  calc
    _ ≤ Nat.card (g.Rules × (Fin r → A)) := Finite.card_le_of_injective m hInj
    _ = _ := by simp [Nat.card_prod, RTG.ruleCount, Nat.card_eq_fintype_card, Fintype.card_fun]

end P10
