import P13.MeteredFixedOperators
import P13.MeteredOneHoleOperator

open P13 P11.FixedTyping P11.WordWork
open P13.MCFG.TupleLearning.NativeLearner.Metered

namespace MeteredFixedOperatorsSmoke
local instance : Semigroup Unit where
  mul _ _ := ()
  mul_assoc _ _ _ := rfl

def obs : PosWord Bool →ₙ* Unit := ⟨fun _ => (),fun _ _ => rfl⟩
def yesWord : Word Bool := FreeMonoid.of true
def noWord : Word Bool := FreeMonoid.of false
def hf : 0<1 := by decide

#guard (longestInput [yesWord,yesWord,1]).value==1
#guard (ordinaryRun obs [yesWord] hf 0 yesWord).value
#guard !(ordinaryRun obs [yesWord] hf 0 noWord).value
#guard (reducedRun obs 1 [false,true] [yesWord] [yesWord] (fun _ => .ret true) hf 0 yesWord).value
#guard !(reducedRun obs 1 [false,true] [yesWord] [yesWord] (fun _ => .ret true) hf 0 noWord).value
#guard (P13.Collect.ShapeRecognizer.fixedRecognize [false,true] 1 0 yesWord).value
#guard !(P13.Collect.ShapeRecognizer.fixedRecognize [false,true] 1 0 (yesWord*yesWord)).value

#check @ordinaryRun_steps
#check @fixedReducedRun_steps
#check @P13.OneHole.Metered.verified_oneHole_update
end MeteredFixedOperatorsSmoke
