import P13.ExchangeDisplayWitness

/-! A semantic replacement is backed by a literal same-slot
grammar change and a distributional equivalence to the proposed
word. This permits collected words not themselves derivable at
the original nonterminal, without changing any exterior. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A} {X Z : N} {p : Parse G X}

structure DistChange (p : Parse G X) (l r : ℕ) where
  actual : ParseChange p l r
  word : Word A
  dist : WordDist G.lang (FreeMonoid.ofList actual.factor) word

namespace DistChange

def literal {l r : ℕ} (d : ParseChange p l r) : DistChange p l r :=
  ⟨d,FreeMonoid.ofList d.factor,WordDist.refl _⟩

theorem factor_shared {l r T : ℕ} (d : DistChange p l r) (h : l≤r)
    (C : ParseContext G X Z) (hZ : Z∈G.initial) (short : ShortChoice G T) :
    FreeMonoid.ofList (C.prefixWord++p.yield.take l)*d.word*
      FreeMonoid.ofList (p.yield.drop r++C.suffixWord) ∈ G.lang :=
  (d.dist _ _).mp (d.actual.factor_mem_in_context C hZ short h)

theorem short_context {l r T : ℕ} [Fintype N] (d : DistChange p l r)
    (hlr : l≤r) (hr : r≤p.yield.length)
    (C : ParseContext G X Z) (hZ : Z∈G.initial) (short : ShortChoice G T) :
    ∃ l r : Word A, l.length+r.length≤2*((2*p.height+1)*T)+Fintype.card N*T ∧
      l*d.word*r∈G.lang := by
  obtain ⟨l,r,hE,hMem⟩ := d.actual.short_outer_context p C hZ short hlr hr
  exact ⟨l,r,hE,(d.dist l r).mp hMem⟩

def append {l m r : ℕ} (d : DistChange p l m) (e : DistChange p m r)
    (hl : l≤m) (hr : m≤r) : DistChange p l r :=
  { actual := d.actual.append e.actual hl hr
    word := d.word*e.word
    dist := by
      rw [ParseChange.factor_append,FreeMonoid.ofList_append]
      exact (d.dist.append_right _).trans (e.dist.append_left _) }

theorem append_word {l m r : ℕ} (d : DistChange p l m) (e : DistChange p m r)
    (hl : l≤m) (hr : m≤r) : (d.append e hl hr).word=d.word*e.word := rfl

end DistChange
end P13.OneHole
