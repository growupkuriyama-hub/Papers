import P11.MeteredWordUpdate

namespace P11.WordWork.MeteredWordUpdateSmoke

open Update
private def f (_ : Bool) : ℕ := 1
private def a := [false]
private def q := run f [a]

-- The first repeat installs a new list code; the second leaves it unchanged.
example : q.code = [a] := by native_decide
example : (tickWithGrammar f q a).value.1.code = [a,a] := by native_decide
example : (tick f (tick f q a).value a).value.code = [a,a] := by native_decide
example : ((tickWithGrammar f q a).value.2.initial).length = 2 := by native_decide
example : (tickWithGrammar f q a).steps ≤ 1800*(Factors.budget (a::q.seen))^30 :=
  tickWithGrammar_steps f q a (run_suffix f [a])

end P11.WordWork.MeteredWordUpdateSmoke
