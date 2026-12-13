import P13.DiagonalEvidenceNecessity

open P13.MCFG P13.Lower

-- At depth one the reduced tree is a genuine, distinct successful
-- word of the comparison class; the text argument has a target.
example : Source.reduced ∈ WitnessGrammar.reducedWord 1 :=
  WitnessGrammar.reducedWord_has_reduced (by decide)

#check @Successful.trim_thick_of_live
#check @TestCode.deletedNative_lang
#check @TestCode.deletedNative_admitted
#check @TestCode.chosen_word_set_cost
#check @TestCode.lock_cost
#check @diagonal_required_word
