import P13.OrdinaryTuplePool
import P13.ReducedTupleSearch
import P13.MCFGTemplateEquality

open P13 P13.MCFG

namespace FiniteRuleSearchSmoke

abbrev Arity (_ : Fin 1) := 2
def good : Fin 1→List (Symbol Bool Arity) :=
  fun _ => [.inr ⟨0,0⟩,.inl false,.inr ⟨0,1⟩]
def bad : Fin 1→List (Symbol Bool Arity) :=
  fun _ => [.inr ⟨0,0⟩,.inr ⟨0,1⟩]

-- The exact same two variables, with and without the positive gap.
example : (TemplateValidation.validate good).isSome=true := by decide
example : (TemplateValidation.validate bad).isSome=false := by decide

-- Compressing literal blocks leaves the exact template intact.
example : LiteralBlocks.decode (LiteralBlocks.encode (good 0))=good 0 :=
  LiteralBlocks.decode_encode _

#check @TemplateValidation.validate_complete
#check @LiteralBlocks.entire_block_cap
#check @BlockTemplateSearch.rowTable_complete
#check @TupleLearning.Candidates.names_exact
#check @TupleLearning.Candidates.names_count
#check @TupleLearning.Candidates.ordinary_pass_enumerated
#check @TupleLearning.Candidates.reduced_pass_enumerated

end FiniteRuleSearchSmoke
