import P13.GuardedGroupBound

open P13 P13.OneHole P11.FixedTyping

private def a : Word Bool := FreeMonoid.ofList [false]
private def z : Word Bool := FreeMonoid.ofList [true]

-- Varying front powers, a two-letter shortened gap and an empty gap.
-- The first power counts even when the remaining display on its own is short.
example : (a^3*displayed z [(a*a)*a^0,1*a^2]).length=10 := by decide

example : (a^3*displayed z [(a*a)*a^0,1*a^2]).length≤18 := by
  have h := prefixed_display_length a z 2 4 [(a*a,0),(1,2)] 3 (by decide) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro w hw
    rcases hw with hw|hw <;> subst w <;> decide)
  exact h

-- The exact same proof budget must not ignore the first three copies.
example : (displayed z [(a*a)*a^0,1*a^2]).length≤7 ∧
    ¬ (a^3*displayed z [(a*a)*a^0,1*a^2]).length≤7 := by decide

#check @common_short_changes
