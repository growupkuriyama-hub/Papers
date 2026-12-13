import P13.ShortestPowerSlot

open P13.OneHole P11.FixedTyping P11.FixedTyping.LocalPeriod

-- Both cuts are strictly between copies of the same period.
example : ∃ (u v : List Char) (k : ℕ),
    "baba".toList=u++powerWord ['a','b'] k++v ∧ u.length+v.length≤4 ∧ k≤3 :=
  factor_of_power (a:=['a','b']) (l:=['a']) (r:=['b']) (R:=3) (by decide) (by decide)

private def a : PosWord Char :=
  ⟨FreeMonoid.ofList ['a'],by
    intro h
    have hh := congrArg FreeMonoid.length h
    change 1=0 at hh
    omega⟩

-- A residue is still positive even when the language does not
-- distinguish any two powers.
example : ∃ j : ℕ, 0<j ∧ (j : WithTop ℕ)≤min (5 : WithTop ℕ)
    (period (Set.univ : Set (FreeMonoid Char)) a) ∧
    WordDist (Set.univ : Set (FreeMonoid Char)) (a.val^5) (a.val^j) :=
  positive_residue_cutoff a (by decide)

#check @outside_bounded_regular
#check @slot_decomposition
#check @local_power_in_slot
