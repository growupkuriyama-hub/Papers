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

/-- A genuine reaching derivation with a hole at nonterminal X.
The outer nonterminal and every sibling are part of the certificate. -/
inductive ParseContext (G : BinaryCFG N A) (X : N) : N → Type _ where
  | hole : ParseContext G X X
  | unit {Y Z} : G.single Y Z → ParseContext G X Z → ParseContext G X Y
  | left {Y Z V} : G.pair Y Z V → ParseContext G X Z → Parse G V → ParseContext G X Y
  | right {Y Z V} : G.pair Y Z V → Parse G Z → ParseContext G X V → ParseContext G X Y

namespace ParseContext

variable {X Y : N}

def plug (p : Parse G X) : {Y : N} → ParseContext G X Y → Parse G Y
  | _, .hole => p
  | _, .unit h c => .unit h (plug p c)
  | _, .left h c t => .fork h (plug p c) t
  | _, .right h t c => .fork h t (plug p c)

def prefixWord : {Y : N} → ParseContext G X Y → List A
  | _, .hole => []
  | _, .unit _ c => c.prefixWord
  | _, .left _ c _ => c.prefixWord
  | _, .right _ t c => t.yield ++ c.prefixWord

def suffixWord : {Y : N} → ParseContext G X Y → List A
  | _, .hole => []
  | _, .unit _ c => c.suffixWord
  | _, .left _ c t => c.suffixWord ++ t.yield
  | _, .right _ _ c => c.suffixWord

theorem plug_yield (c : ParseContext G X Y) (p : Parse G X) :
    (c.plug p).yield = c.prefixWord ++ p.yield ++ c.suffixWord := by
  induction c <;> simp [plug, prefixWord, suffixWord, Parse.yield, List.append_assoc, *]

theorem plug_mem_lang (c : ParseContext G X Y) (hY : Y ∈ G.initial) (p : Parse G X) :
    FreeMonoid.ofList c.prefixWord * FreeMonoid.ofList p.yield * FreeMonoid.ofList c.suffixWord ∈ G.lang := by
  rw [← FreeMonoid.ofList_append, ← FreeMonoid.ofList_append, ← c.plug_yield]
  exact (c.plug p).mem_lang hY

end ParseContext

end BinaryCFG
end P11.FixedTyping
