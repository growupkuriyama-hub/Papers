import P13.LowerPaddedSubstitution
import P13.LowerTestWitness
import P13.DeleteOutputType
import P13.LowerFiveSource
import P13.LowerFiveCodeTypes
import P13.LowerTagRecovery

open P13.Lower P13.Lower.SourceParser FreeMonoid

-- The close tokens are not interchangeable with their openings.
example : run [.full,.leaf,.leaf,.closeFull] [.task 1]=some [] := by decide
example : run [.full,.leaf,.leaf,.full] [.task 1]=none := by decide
example : run [.reduced,.leaf,.closeReduced] [.task 1]=some [] := by decide
example : (fullWord 4).length=46 := by decide

-- Deliberately nonprimitive blocks, plus nonempty outer pads.
private def a : P13.Word Bool := ofList [false,false]
private def b : P13.Word Bool := ofList [false,true]
private def xi : P13.Word Bool := ofList [true,true,true]
private def P : P13.Word Bool := ofList [true]
private def Q : P13.Word Bool := ofList [false]
example : P.length+Q.length<xi.length*a.length := by decide
example : ((code a b xi Source.reduced).length)=58 := by decide

#check @source_substitution
#check @boundary_word
#check @visible_tag
#check @P13.DeleteOutputType.empty_deletion_needs_nonempty

-- Padding multipliers may be identities; the construction handles both.
#check @P13.Lower.testCode_exists
#check @P13.Lower.TestCode.passing_exponential

#check @P13.Lower.transport_word_splice
#check @P13.Lower.padded_substitutable
#check @P13.Lower.TestCode.subOne_target
