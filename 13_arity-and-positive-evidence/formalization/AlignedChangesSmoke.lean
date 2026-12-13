import P13.WindowRank
import P13.ExchangeAC

open P13.OneHole P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

private def grammar : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩

private def leaf (c : Char) : Parse grammar () := .leaf (a:=c) trivial
private def fork (p q : Parse grammar ()) : Parse grammar () := .fork trivial p q
private def ab := fork (leaf 'a') (leaf 'b')
private def p := fork (leaf 'x') (fork ab (fork ab (fork ab (leaf 'y'))))
private def short : ShortChoice grammar 1 := fun {X} _ => by
  cases X
  exact ⟨leaf 'a',by decide⟩

-- An unchanged aligned interval is literally the indicated power.
example : (ParseChange.unchanged p 3 7).factor="abab".toList :=
  unchanged_aligned_power p ['x'] ['a','b'] ['y'] 3 1 2 rfl (by decide)

-- A window minimum is chosen among actual bounded edits of the
-- original derivation. An unchanged aligned factor is a witness.
example : Nonempty (WindowChange p 1 7 4) :=
  WindowChange.nonempty_of_unchanged (l:=3) (r:=7) (by decide) (by decide)
    (by decide) (by decide) (by decide)

example : ∃ d : ParseChange p 3 7, d.factor.length≤(2*p.height+1)*1 :=
  ParseChange.factor_short p short (by decide) (by decide)
