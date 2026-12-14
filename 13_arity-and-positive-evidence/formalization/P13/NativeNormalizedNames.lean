import P13.NativeTargetWitness
import P13.ReducedContextNames

/-! Reducing the words in a target's name plan is contextual. Only
afterward do we normalize whole witness sentences; no concatenation
law for the normalizer is assumed or used. -/
namespace P13.MCFG.TupleLearning.NativeLearner
open P11.FixedTyping P13.Lower P13.TupleContext P13.Collect

variable {A S : Type*} {N : Type} [Fintype A] [DecidableEq A]
variable [Semigroup S] [Fintype S] [DecidableEq S]
variable {f h τ U : ℕ} {s : PosWord A →ₙ* S} {G : CountedMCFG A N}

def TargetNames.reduced (P : TargetNames s G τ U)
    (hF : ∀ X, G.grammar.fan X≤f) (hfh : f≤h)
    (hL : SubUpTo s G.lang h) (hTwo : 2≤h) : TargetNames s G τ U :=
  let h2 : SubTwo G.lang s := (subAt_two_iff s G.lang).mp (hL 2 (by decide) hTwo)
  {
    context := fun X => ReducedNames.context s (P.context X)
    name := fun X θ => ReducedNames.tuple s (P.name X θ)
    context_length := fun X => by rw [ReducedNames.context_length]; exact P.context_length X
    reaches := fun X t => by
      have he := (ReducedNames.change_context s h2 (P.context X) t.eval) 1 1
      exact (by simpa only [accepts,one_mul,mul_one] using he : _ ↔ _).mp (P.reaches X t)
    name_length := fun X θ => by rw [ReducedNames.tuple_length]; exact P.name_length X θ
    name_type := fun X θ => (ReducedNames.tuple_type s _).trans (P.name_type X θ)
    name_accepted := fun X θ => (ReducedNames.display_iff s h2 _ _).mp (P.name_accepted X θ)
    name_equiv := fun X t => by
      have he := (ReducedNames.change_context s h2 (P.context X) t.eval) 1 1
      have hE : (ReducedNames.context s (P.context X)).accepts G.lang t.eval :=
        (by simpa only [accepts,one_mul,mul_one] using he : _ ↔ _).mp (P.reaches X t)
      let θ := realized s t
      have hY := (ReducedNames.display_iff s h2 _ _).mp (P.name_accepted X θ)
      have hΘ := (ReducedNames.tuple_type s (P.name X θ)).trans (P.name_type X θ)
      exact hL _ (G.grammar.fan_pos X) ((hF X).trans hfh) hΘ.symm ⟨_,hE,hY⟩
  }

def InNormalRange (s : PosWord A →ₙ* S) (L : Set (Word A)) : Prop :=
  ∀ w, normalize s w∈L

theorem reduced_shortName_range (hF : ∀ X, G.grammar.fan X≤f) (P : TargetNames s G τ U)
    (hfh : f≤h) (hL : SubUpTo s G.lang h) (hTwo : 2≤h)
    {L : Set (Word A)} (hMap : InNormalRange s L)
    (X : N) (θ : Realized s G.grammar X) (i : Fin ((targetSort G.grammar hF X).val+1)) :
    (shortName hF (P.reduced hF hfh hL hTwo) X θ i).val∈L :=
  hMap _

theorem reduced_shortContext_range (hF : ∀ X, G.grammar.fan X≤f) (P : TargetNames s G τ U)
    (hfh : f≤h) (hL : SubUpTo s G.lang h) (hTwo : 2≤h)
    {L : Set (Word A)} (hMap : InNormalRange s L) (X : N) :
    let E := shortContext hF (P.reduced hF hfh hL hTwo) X
    E.left∈L ∧ (∀ i,(E.gaps i).val∈L) ∧ E.right∈L := by
  have cast_normal {d e : ℕ} (he : d=e) (E : TupleContext A d) :
      let E' := castContext he (ReducedNames.context s E)
      E'.left∈L ∧ (∀ i,(E'.gaps i).val∈L) ∧ E'.right∈L := by
    subst e
    exact ⟨hMap _,fun i => hMap _,hMap _⟩
  exact cast_normal (targetSort_spec G.grammar hF X) (P.context X)

end P13.MCFG.TupleLearning.NativeLearner
