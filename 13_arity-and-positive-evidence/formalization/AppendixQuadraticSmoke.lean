import P13.AppendixBinarySummary
import P13.AppendixRadixAligned

example : P13.AppendixBinary.size 1 1=21 := by native_decide
example : P13.AppendixBinary.bound 1 1=3 := by decide
example : (P13.AppendixBinary.pure 2 2).toList=[false,false,false,false] := by decide
example : (P13.AppendixRadix.pure 2 2).length=8 := by decide

#check P13.AppendixBinary.least_marked_thickness
#check P13.AppendixBinary.native_quadratic
#check P13.AppendixBinary.must_see_abstract
#check P13.AppendixBinary.fibre_condition
#check P13.AppendixBinary.no_size_polynomial_times_thickness
#check P13.AppendixBinary.no_size_polynomial_times_plain
#check P13.AppendixRadix.promised
#check P13.AppendixRadix.restricted_condition
#check P13.AppendixRadix.unique_passing
