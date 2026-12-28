import P13.PrintedBoundary
import P13.PrintedThickness

/-! Definitions 2.1(b) and 3.1, Section 3.2 and Corollaries 3.12 and 7.5 in the wording of the
manuscript at a5115ff. -/
open P13.Printed

#check @witness_characteristic
#check @short_representatives
#check @lemma_3_2
#check @yields_eq
#check @refined_language
#check @symbol_class
#check @good_rules
#check @mainOperator_printed
#check @update_samples
#check @witness_samples
#check @reduced_printed
#check @suffices_iff
#check @all_letter_assignments

-- The names of the operator, the symbols of G^M and the witness set are the printed ones.
example {A S : Type} [Semigroup S] (s : P11.FixedTyping.PosWord A →ₙ* S) (L : Set (List A))
    (x y : P13.General.Tup A) : Equiv s L x y ↔ ty s x = ty s y ∧ dist L x = dist L y := Iff.rfl

example {A S : Type} [Semigroup S] (s : P11.FixedTyping.PosWord A →ₙ* S) (K : Set (List A))
    (x z : P13.General.Tup A) :
    Approx s K x z ↔ ty s x = ty s z ∧ (dist K x ∩ dist K z).Nonempty := Iff.rfl

#print axioms P13.Printed.sub_iff
#print axioms P13.Printed.promise_iff
#print axioms P13.Printed.word_equiv
#print axioms P13.Printed.word_congruence
#print axioms P13.Printed.empty_class
#print axioms P13.Printed.promise_with_empty
#print axioms P13.Printed.promise_without_empty
#print axioms P13.Printed.child_observed
#print axioms P13.Printed.good_template_equiv
#print axioms P13.Printed.names_sound
#print axioms P13.Printed.mrec_sound
#print axioms P13.Printed.rec_sound
#print axioms P13.Printed.lemma_3_2
#print axioms P13.Printed.capped_language
#print axioms P13.Printed.uncapped_language
#print axioms P13.Printed.rec_language
#print axioms P13.Printed.trace_tr
#print axioms P13.Printed.yields_eq
#print axioms P13.Printed.refined_language
#print axioms P13.Printed.refined_rules
#print axioms P13.Printed.refined_letters
#print axioms P13.Printed.symbol_context
#print axioms P13.Printed.symbol_class
#print axioms P13.Printed.good_symbols
#print axioms P13.Printed.symbol_count
#print axioms P13.Printed.rule_symbols
#print axioms P13.Printed.omega_spec
#print axioms P13.Printed.omega_equiv
#print axioms P13.Printed.chi_spec
#print axioms P13.Printed.chi_start
#print axioms P13.Printed.omegaRule_equiv
#print axioms P13.Printed.wit_subset
#print axioms P13.Printed.wit_length
#print axioms P13.Printed.yields_reconstructed
#print axioms P13.Printed.witness_general
#print axioms P13.Printed.wit_finite
#print axioms P13.Printed.witness_characteristic
#print axioms P13.Printed.short_representatives
#print axioms P13.Printed.witness_short
#print axioms P13.Printed.uncapped_iff
#print axioms P13.Printed.mem_enlarged
#print axioms P13.Printed.mainOperator_printed
#print axioms P13.Printed.update_samples
#print axioms P13.Printed.reduced_printed
#print axioms P13.Printed.refined_rule_depends
#print axioms P13.Printed.rule_count
#print axioms P13.Printed.wit_count
#print axioms P13.Printed.witness_samples
#print axioms P13.Printed.good_rules
#print axioms P13.Printed.marked_no_typing
#print axioms P13.Printed.palindromes_no_typing
#print axioms P13.Printed.copies_no_typing
#print axioms P13.Printed.palindromes_one_hole
#print axioms P13.Printed.palindromesOver_one_hole
#print axioms P13.Printed.Shorter.all_words
#print axioms P13.Printed.Shorter.only_yield
#print axioms P13.Printed.Shorter.yield_length
#print axioms P13.Printed.Shorter.representative
#print axioms P13.Printed.EmptyParts.yields
#print axioms P13.Printed.EmptyParts.second_empty
#print axioms P13.Printed.EmptyParts.language
#print axioms P13.Printed.EmptyParts.long_sentence
#print axioms P13.Printed.suffices_iff
#print axioms P13.Printed.all_letter_assignments
#print axioms P13.Printed.two_holes_suffice
#print axioms P13.Printed.semigroup_does_not_decide
#print axioms P13.Printed.Shorter.trim
#print axioms P13.Printed.Shorter.thickness
#print axioms P13.Printed.EmptyParts.trim
#print axioms P13.Printed.EmptyParts.thickness
