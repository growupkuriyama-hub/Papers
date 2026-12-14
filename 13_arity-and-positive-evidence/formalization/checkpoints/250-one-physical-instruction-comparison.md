# Checkpoint 250: one complete physical instruction test

The manuscript and PDFs are unchanged. All files are in the Paper 13
formalization folder. The new calls are for Proposition 9.2's
independent standard nonacceptance compiler, not additional
paper-specific theorem assertions.

* `candidate_compare_first` compares actual ordinals and changes
  only the result flag. The wider re-encoder now also supplies the
  exact preservation of its radices, not only its outside frame.
* `selected_next_compare_first` links the real word-and-head update
  and the tag of its first exit to the successful repacking branch
  or to comparison with rejecting ordinal 1. The proposed target
  is not unpacked, is not overwritten, and can take any ordinal.
  Both invalid boundaries are treated as rejection.
* `chosen_instruction_compare_first` includes all three source
  instruction forms, relates their concrete aligned call to the
  true `packedOrdinalStep`, and returns the equality bit. It is
  parametric in the *selected* program choice and the physically
  prepared source fields. Dispatching the choice from the three
  read tags and iterating the fixed finite choice set are separate.

Five executable physical regressions exercised the successful
replacement/advance/repack, a wrong proposed live target, both
boundary-failure cases with reject=1 and a wrong target after an
overrun. The standalone Lake build, four new named axiom checks
and all 211 frozen hashes passed.

Next: use the existing actual source unpack/read calls from
checkpoints 245–248 to route finite control, input symbol and
work bit to the fixed choices; assemble the complete physical
non-idle reader in the graph stream and carry prepared metadata.
Then discharge the two forms of virtual-input composition in
checkpoint 248. No final standard completeness claim is made here.
