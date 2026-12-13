import P13.InternalClasses

open P13 P13.Completion P13.MCFG

-- An empty right exterior is allowed: the last token is a hole.
example :
    ∃ E : TupleContext Unit 1,
      ([Token.hole 0] : List (Token Unit 1)) = contextTokens E :=
  TreeFrame.context_of_separated (by decide) () _ (by decide)
    (List.chain'_singleton _)

#check @TreeFrame.root_context
#check @actual_short_exterior
#check @internalPattern_realizes
#check @short_internal_classes
#check @short_root_types
