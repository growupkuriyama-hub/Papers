import P11.MeteredWordQuery

namespace P11.WordWork.MeteredWordQuerySmoke

private def flat (_ : Bool) : ℕ := 1
private def distinct (a : Bool) : ℕ := if a then 0 else 1

-- Exercise matching and nonmatching type/context cases before the chart.
example : ([false],[true]) ∈
    (Factors.compile flat [[false,false],[false,true]]).value.unit := by native_decide
example : ([false],[true]) ∉
    (Factors.compile distinct [[false,false],[false,true]]).value.unit := by native_decide
example : ([false],[true]) ∉
    (Factors.compile flat [[false,false],[true,true]]).value.unit := by native_decide

example : (Span.query flat [[false]] [false]).value=true := by native_decide
example : (Span.query flat [[false]] [true]).value=false := by native_decide
example : (Span.query flat ([] : List (List Bool)) []).value=false := by native_decide
example : (Span.query flat [[]] []).value=true := by native_decide

example : (Factors.compile flat [[false,false],[false,true]]).steps ≤
    100*(Factors.budget [[false,false],[false,true]])^8 := by
  exact (Factors.compile_bounds flat [[false,false],[false,true]]).1

end P11.WordWork.MeteredWordQuerySmoke
