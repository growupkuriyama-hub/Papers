import P13.MCFGTrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sigma.Basic

/-! Structural equality of finite rules, ignoring only their
proof fields. This keeps all finite tables executable. -/
namespace P13.MCFG
variable {A N : Type*} [DecidableEq A] [DecidableEq N]
variable {F : N→ℕ} {X : N}

abbrev ShapeSyntax (A N : Type*) (F : N→ℕ) (X : N) :=
  (k : ℕ) × (c : Fin k→N) × (Fin (F X)→List (Symbol A (fun i => F (c i))))

def Shape.syntax (r : Shape A N F X) : ShapeSyntax A N F X :=
  ⟨r.rank,r.child,r.template.body⟩

omit [DecidableEq A] [DecidableEq N] in
theorem Shape.syntax_injective : Function.Injective (Shape.syntax : Shape A N F X → _) := by
  rintro ⟨k,c,r⟩ ⟨l,d,s⟩ h
  have hK : k=l := congrArg Sigma.fst h
  subst l
  have hh := eq_of_heq (Sigma.mk.inj h).2
  have hc : c=d := congrArg Sigma.fst hh
  subst d
  have ht := eq_of_heq (Sigma.mk.inj hh).2
  cases r
  cases s
  cases ht
  rfl

instance shapeSyntaxDecidableEq : DecidableEq (Shape A N F X) :=
  fun r s => decidable_of_iff (r.syntax=s.syntax) Shape.syntax_injective.eq_iff

end P13.MCFG
