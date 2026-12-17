import P11.ListWorkChart
import P11.MeteredWordFactors

namespace P11.WordWork.ListCostSmoke

open Chart

private def rules : List (Rule Bool) := [(false,[]),(true,[false,false])]
private def pool : List Bool := [false,true,true]

example : (solve eqAtom pool rules [true]).value=true := by decide
example : (solve eqAtom pool [(false,[true]),(true,[false])] [true]).value=false := by decide
example : (solve eqAtom pool rules [true]).steps≤solveCap 3 1 2 2 1 := by decide

example : (eqWord [false,false,true] [false,true,true]).steps=2 := by decide
example : (eqWord [false,false,true] [false,false,true]).steps=4 := by decide
example : (Factors.occurrences [[true,false]]).value.length=6 := by decide
example : (Factors.occurrences [([] : List Bool)]).value=[([],[],[])] := by decide

end P11.WordWork.ListCostSmoke
