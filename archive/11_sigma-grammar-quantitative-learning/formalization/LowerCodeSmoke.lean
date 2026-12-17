import P11.LowerTokenRecovery
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open FreeMonoid
open P11.FixedTyping.LowerSourceParser P11.FixedTyping.LowerCodeWords
open P11.FixedTyping.LowerCodePositions P11.FixedTyping.LowerEncodedMarkers

private def a : FreeMonoid Nat := ofList [0,0,1]
private def b : FreeMonoid Nat := ofList [0,1,0]
private def xi : FreeMonoid Nat := ofList [1]
private def encoded := encode a b xi [.leaf,.full,.reduced]

private def starts (word sub : List Nat) : List Nat :=
  (List.range (word.length+1)).filter (fun i => (word.drop i).take sub.length == sub)

example : starts encoded.toList (a^9).toList = [3,51,99] := by decide

-- Omitting the distinction between a and b creates a false occurrence at offset zero.
example : (0 : ℕ) ∈ starts (encode a a xi [.leaf]).toList (a^9).toList := by decide

example : width a xi = 48 ∧ offset a xi = 39 := by decide
example : countBefore 48 39 39 = 0 ∧ countBefore 48 39 40 = 1 := by decide
example : countBefore 48 39 87 = 1 ∧ countBefore 48 39 88 = 2 := by decide

example : (code a b xi .leaf).toList.take 39 ≠ (code a b xi .full).toList.take 39 := by decide
example : (code a b xi .leaf).toList.drop 39 ≠ (code a b xi .full).toList.drop 39 := by decide
example : (code a b xi .leaf).toList.take 34 = (code a b xi .full).toList.take 34 := by decide
