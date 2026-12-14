import P13.MeteredCompiledQuery
import P13.MeteredReducedRows

open P13 P13.MCFG P13.MCFG.TupleLearning
open P13.MCFG.TupleLearning.NativeLearner.Metered
open P13.MCFG.TupleLearning.Candidates.Metered
open P11.FixedTyping

namespace MeteredCompiledQuerySmoke
local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

def obs : PosWord Bool →ₙ* Unit := ⟨fun _ => (),fun _ _ => rfl⟩
def datum : Word Bool := FreeMonoid.of true
def incorrect : Word Bool := FreeMonoid.of false
def source : RowProgram Bool 1 := fun _ a b =>
  MeteredCompilerRows.reducedRows a b [false,true]

#guard (compileQuery [1,datum] [datum] obs ordinaryReduce (by decide : 0<1) source 0 datum).value
#guard !(compileQuery [1,datum] [datum] obs ordinaryReduce (by decide : 0<1) source 0 incorrect).value
#guard !(compileQuery [1,datum] [datum] obs ordinaryReduce (by decide : 0<1) source 0 1).value
#guard (compileQuery [1,datum] [datum,1] obs ordinaryReduce (by decide : 0<1) source 0 1).value

#check @compileQuery_correct
#check @compileQuery_steps
end MeteredCompiledQuerySmoke
