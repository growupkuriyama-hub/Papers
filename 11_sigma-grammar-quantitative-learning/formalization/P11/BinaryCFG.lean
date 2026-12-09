import P11.FibreWords
import Mathlib.Data.Fintype.Card

/-! The positive binary CFGs used in the word part of Paper 11.
A derivation retains the rule at every occurrence, so replacing a
subderivation by another one at the same nonterminal is type-correct.
Unit rules are permitted; empty yields are not. -/

namespace P11.FixedTyping

structure BinaryCFG (N A : Type*) where
  initial : Set N
  terminal : N → A → Prop
  single : N → N → Prop
  pair : N → N → N → Prop

namespace BinaryCFG

variable {N A : Type*} {G : BinaryCFG N A}

inductive Parse (G : BinaryCFG N A) : N → Type _ where
  | leaf {X a} : G.terminal X a → Parse G X
  | unit {X Y} : G.single X Y → Parse G Y → Parse G X
  | fork {X Y Z} : G.pair X Y Z → Parse G Y → Parse G Z → Parse G X

namespace Parse

variable {X : N}

def yield : {X : N} → Parse G X → List A
  | _, .leaf (a := a) _ => [a]
  | _, .unit _ p => p.yield
  | _, .fork _ p q => p.yield ++ q.yield

theorem yield_ne_nil (p : Parse G X) : p.yield ≠ [] := by
  induction p with
  | leaf => simp [yield]
  | unit _ _ ih => exact ih
  | fork _ _ _ ih _ => simp [yield, ih]

def height : {X : N} → Parse G X → ℕ
  | _, .leaf _ => 1
  | _, .unit _ p => p.height + 1
  | _, .fork _ p q => max p.height q.height + 1

def nodes : {X : N} → Parse G X → ℕ
  | _, .leaf _ => 1
  | _, .unit _ p => p.nodes + 1
  | _, .fork _ p q => p.nodes + q.nodes + 1

theorem height_pos (p : Parse G X) : 0 < p.height := by cases p <;> simp [height]

end Parse

/-- The actual language of derivations whose root is initial, viewed
in the free monoid so that the empty context is available. -/
def lang (G : BinaryCFG N A) : Set (FreeMonoid A) :=
  {w | ∃ X ∈ G.initial, ∃ p : Parse G X, FreeMonoid.ofList p.yield = w}

theorem Parse.mem_lang {X : N} (p : Parse G X) (hX : X ∈ G.initial) :
    FreeMonoid.ofList p.yield ∈ G.lang := ⟨X,hX,p,rfl⟩

end BinaryCFG
end P11.FixedTyping
