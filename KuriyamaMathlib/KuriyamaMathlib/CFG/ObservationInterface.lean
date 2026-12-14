import KuriyamaMathlib.Paper09.ObservationDuality

/-! A reusable interface for finite observations on words. Surjectivity
ensures semantic rule-fibre consistency is equivalent to syntactic
typing, even on unreachable or unproductive grammar symbols. -/
namespace KuriyamaMathlib
open LeanCfgProject.TCS1
universe u v w
variable {α : Type u} {N : Type v} {M : Type w}

structure WordObservation (α : Type u) (M : Type w) where
  eval : Word α → M
  identity : M
  mul : M → M → M
  eval_nil : eval [] = identity
  eval_append : ∀ x y, eval (x++y) = mul (eval x) (eval y)
  onto : Function.Surjective eval

theorem FiniteSemigroupTyping.eval_surjective {S : Type w} [Semigroup S] [Fintype S]
    (T : FiniteSemigroupTyping α S) : Function.Surjective T.eval := by
  intro s
  cases s with
  | none => exact ⟨[],rfl⟩
  | some s =>
    obtain ⟨a,w,hw⟩ := T.onto s
    exact ⟨a::w,congrArg some hw⟩

def FiniteSemigroupTyping.observation {S : Type w} [Semigroup S] [Fintype S]
    (T : FiniteSemigroupTyping α S) : WordObservation α (Option S) :=
  ⟨T.eval,none,freshMul,rfl,T.eval_append,T.eval_surjective⟩

def untypedObservation (α : Type u) : WordObservation α Unit :=
  ⟨forgetObservation,(),fun _ _ => (),rfl,fun _ _ => rfl,fun s => ⟨[],by cases s; rfl⟩⟩

theorem rhs_realizes_fibers_nonempty (O : WordObservation α M) (τ : N → M)
    (rhs : List (MixedSymbol N α)) :
    ∃ w, RhsRealizes (fun A => fiber O.eval (τ A)) rhs w := by
  induction rhs with
  | nil => exact ⟨[],rfl⟩
  | cons a r ih =>
    obtain ⟨y,hy⟩ := ih
    cases a with
    | inr a => exact ⟨a::y,y,rfl,hy⟩
    | inl A =>
      obtain ⟨x,hx⟩ := O.onto (τ A)
      exact ⟨x++y,x,y,rfl,hx,hy⟩

theorem ruleFiberConsistent_iff_syntactic (O : WordObservation α M)
    (R : MixedRules N α) (τ : N → M) :
    RuleFiberConsistent R O.eval τ ↔
      ∀ A rhs, R A rhs → τ A = rhsType O.eval τ O.identity O.mul rhs := by
  constructor
  · intro h A rhs hr
    obtain ⟨w,hw⟩ := rhs_realizes_fibers_nonempty O τ rhs
    have ht : O.eval w = τ A := h _ (fun _ _ hx => hx) A rhs hr hw
    have hy := rhs_realizes_type O.eval τ O.identity O.mul O.eval_nil
      O.eval_append (fun B => fiber O.eval (τ B)) (fun _ _ hx => hx) rhs w hw
    exact ht.symm.trans hy
  · exact ruleFiberConsistent_of_types R O.eval τ O.identity O.mul O.eval_nil O.eval_append

structure ObservationRefinement {H : Type v} (coarse : WordObservation α M)
    (fine : WordObservation α H) where
  factor : H → M
  factor_eval : ∀ w, coarse.eval w = factor (fine.eval w)

theorem ObservationRefinement.factor_identity {H : Type v}
    {coarse : WordObservation α M} {fine : WordObservation α H}
    (r : ObservationRefinement coarse fine) :
    r.factor fine.identity = coarse.identity := by
  rw [← fine.eval_nil,← r.factor_eval,coarse.eval_nil]

theorem ObservationRefinement.factor_mul {H : Type v}
    {coarse : WordObservation α M} {fine : WordObservation α H}
    (r : ObservationRefinement coarse fine) (x y : H) :
    r.factor (fine.mul x y) = coarse.mul (r.factor x) (r.factor y) := by
  obtain ⟨u,hu⟩ := fine.onto x
  obtain ⟨v,hv⟩ := fine.onto y
  rw [← hu,← hv,← fine.eval_append,← r.factor_eval,coarse.eval_append,
    ← r.factor_eval,← r.factor_eval]

theorem ObservationRefinement.coarsen_rules {H : Type v}
    {coarse : WordObservation α M} {fine : WordObservation α H}
    (r : ObservationRefinement coarse fine) (R : MixedRules N α) (τ : N → H)
    (h : RuleFiberConsistent R fine.eval τ) :
    RuleFiberConsistent R coarse.eval (fun A => r.factor (τ A)) :=
  rule_typed_coarsen R fine.eval coarse.eval τ r.factor fine.identity coarse.identity
    fine.mul coarse.mul r.factor_eval r.factor_identity r.factor_mul
    coarse.eval_nil coarse.eval_append ((ruleFiberConsistent_iff_syntactic fine R τ).mp h)

def ObservationRefinement.forget (O : WordObservation α M) :
    ObservationRefinement (untypedObservation α) O :=
  ⟨fun _ => (),fun _ => rfl⟩

end KuriyamaMathlib
