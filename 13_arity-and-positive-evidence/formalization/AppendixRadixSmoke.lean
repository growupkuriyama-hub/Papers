import P13.AppendixRadixSummary

open P13.AppendixRadix

example : (pure 1 (radix 2)).length = 64 := by decide
set_option maxRecDepth 4096 in
example : (pure 2 (radix 2)).length = 512 := by decide
example : radix 0 = 2 ∧ radix 3 = 16 := by decide
example : (2+1)*radix 2 = 24 := by decide

#check grammar_exact
#check grammar_promised
#check every_rule_short
#check radix_thickness
#check passing_singleton
#check no_smaller_thickness_degree
