import P13.TemplateValidation
import Mathlib.Data.Sigma.Basic

/-! Executable equality for positive native rule tables. Proof fields
of well-formed templates are irrelevant; dependent child and output
types are aligned after checking rank and child lists. -/
namespace P13.MCFG

variable {A N : Type*} [DecidableEq A] [DecidableEq N]

def ruleDecidableEq {r d : ℕ} {arity : Fin r→ℕ} :
    DecidableEq (Rule A d arity) := fun p q =>
  decidable_of_iff (p.body=q.body) ⟨fun h => by
    cases p
    cases q
    cases h
    rfl,congrArg Rule.body⟩

def shapeDecidableEq {fan : N→ℕ} {X : N} : DecidableEq (Shape A N fan X) := by
  letI : ∀ {r d} {arity : Fin r→ℕ}, DecidableEq (Rule A d arity) := @ruleDecidableEq A _
  intro p q
  rcases p with ⟨r,k,p⟩
  rcases q with ⟨t,l,q⟩
  by_cases he : t=r
  · subst t
    by_cases hk : l=k
    · subst l
      exact decidable_of_iff (p=q)
        ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩
    · exact isFalse (fun h => hk (by cases h; rfl))
  · exact isFalse (fun h => he (by cases h; rfl))

end P13.MCFG
