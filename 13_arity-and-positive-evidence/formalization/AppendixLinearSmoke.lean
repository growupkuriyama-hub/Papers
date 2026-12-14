import P13.AppendixLinearSummary
import P13.AppendixDeletingType

open P13.AppendixLinear

example : size false true 2 1 = 53 := by native_decide
example : (evidenceWords false true 2 2).card = 3 := by native_decide
example : (∑ w∈evidenceWords false true 2 2,(w.length+1))=27 := by native_decide
example : markAt true 0 (targetWord false true 2 2 1) = [1,6] := by decide

#check P13.DeleteOutputType.filtered_cfg_substitutable
#check P13.DeleteOutputType.rec_must_see
#check P13.DeleteOutputType.both_characteristic_must_see
#check all_subsets_substitutable
#check every_subset_cfg
#check native_every_word
#check abstract_every_word
#check linear_grammar_exact
#check least_thickness
#check least_plain_thickness
#check every_reduced_thickness
#check bunf_size_lower
