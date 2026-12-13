import P13.SafeWidthBound

open P13.OneHole P11.FixedTyping P11.FixedTyping.BinaryCFG

private def G : BinaryCFG Unit Char :=
  ⟨Set.univ,fun _ _ => True,fun _ _ => True,fun _ _ _ => True⟩
private def leaf (c : Char) : Parse G () := .leaf (a:=c) trivial
private def fork (p q : Parse G ()) : Parse G () := .fork trivial p q
private def p := fork (fork (leaf 'a') (leaf 'b')) (leaf 'c')
private def short : ShortChoice G 1 := fun {X} _ => by
  cases X
  exact ⟨leaf 'x',by decide⟩

-- The ordinary cover gives a change in the actual parse, not a
-- change in an unconstrained list. Use the concrete two-letter interval
-- to check the shape of the complete width interface separately.
example : ∃ d : ParseChange p 0 2, d.factor.length≤(2*p.height+1)*1 :=
  ParseChange.factor_short p short (by decide) (by decide)

#check @safe_width_bound
#check @ShortBlock.nonempty_of_long_interval
#check @tape_of_designated
