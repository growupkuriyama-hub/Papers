import P13.SafeAlternation
import P13.ShortChangeContext
import P13.WindowRank

/-! Alternating changes act on consecutive original intervals,
including any unchanged gaps within a block. The original cut
positions are not advanced when an earlier block is shortened. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG
open P13.Observation

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X} [Semigroup T]

/-- The two alternatives are witnessed changes in the same original
tree. The original choice is always the empty edit list. -/
structure ShortBlock (p : Parse G X) (l r : ℕ) where
  pos : l<r
  fit : r≤p.yield.length
  edit : ParseChange p l r
  shorter : edit.factor.length<r-l

namespace ShortBlock

def old {l r : ℕ} (_ : ShortBlock p l r) := ParseChange.unchanged p l r

theorem old_len {l r : ℕ} (b : ShortBlock p l r) : b.old.factor.length=r-l := by
  simp only [old,ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,
    List.length_drop,List.length_take,Nat.min_eq_left b.fit]

end ShortBlock

inductive ShortChain (p : Parse G X) : ℕ → ℕ → ℕ → Type _ where
  | nil (l : ℕ) : ShortChain p l l 0
  | cons {l m r n : ℕ} (b : ShortBlock p l m) (rest : ShortChain p m r n) :
      ShortChain p l r (n+1)

namespace ShortChain

def ordered {l r n : ℕ} : ShortChain p l r n → l≤r
  | .nil _ => le_rfl
  | .cons b tail => b.pos.le.trans tail.ordered

def replay {l r n : ℕ} (flip : Bool) : ShortChain p l r n → ParseChange p l r
  | .nil i => ParseChange.unchanged p i i
  | .cons b tail => (if flip then b.edit else b.old).append
      (tail.replay (!flip)) b.pos.le tail.ordered

theorem replay_length_le {l r n : ℕ} (v : ShortChain p l r n) (flip : Bool) :
    (v.replay flip).factor.length≤r-l := by
  induction v generalizing flip with
  | nil l =>
    simp only [replay,ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,
      List.drop_take_self,List.length_nil,Nat.sub_self,le_refl]
  | cons b v ih =>
    have h := ih (!flip)
    have hle := v.ordered
    cases flip <;> simp only [replay,Bool.false_eq_true,if_false,if_true,ParseChange.factor_append,
      List.length_append,ShortBlock.old_len] <;> have := b.shorter <;> have := b.pos <;> omega

theorem replay_length_lt {l r n : ℕ} (v : ShortChain p l r (n+2)) :
    (v.replay false).factor.length<r-l := by
  cases v with
  | cons b tail =>
    cases tail with
    | cons c rest =>
      have h := rest.replay_length_le false
      have hp := b.pos
      have hq := c.pos
      have hs := c.shorter
      have hl := rest.ordered
      simp only [replay,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true,
        ParseChange.factor_append,List.length_append,ShortBlock.old_len]
      omega

end ShortChain
end P13.OneHole
