import P11.ExecutableWordObserver

namespace P11.FixedTyping.ExecutableWordObserverSmoke
open FreeMonoid DirectWordRec

local instance : DecidableEq (FreeMonoid Bool) := wordListDecEq
local instance : DecidableEq (WithOne ℕ) := inferInstanceAs (DecidableEq (Option ℕ))

private def image (_ : Bool) : ℕ := 1

-- The old type 1 and the fresh identity are distinct.
example : tableTyping image (ofList [true]) ≠ tableTyping image 1 := by native_decide
example : (multiplyLetters image [true,false]).2 = 2 := by decide

-- The actual letter-image interface still accepts the unseen word by
-- the same-type and same-context edge connecting its two letter factors.
example : (machineFromLetterTypes image).accepts
    {ofList [false,false],ofList [false,true]} (ofList [true,true]) = true := by native_decide

end P11.FixedTyping.ExecutableWordObserverSmoke
