import KuriyamaMathlib

open KuriyamaMathlib.Foundation KuriyamaMathlib.TypedWords

-- Check representative public declarations through the single public import.
#check Grammar.refine_lang
#check distribution_congruence
#check semantic_lock_exclusion
#check FixedTyping.wordSubst_extendTyping
#check subTwo_refine
#check Observation.safe_maximal
#check Observation.all_tests_iff_paper11

#print axioms Grammar.refine_lang
#print axioms distribution_congruence
#print axioms semantic_lock_exclusion
#print axioms FixedTyping.wordSubst_extendTyping
#print axioms subTwo_refine
#print axioms Observation.safe_maximal
#print axioms Observation.all_tests_iff_paper11
