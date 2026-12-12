import P11.LowerPhysicalExchange

open FreeMonoid P11.FixedTyping
open P11.FixedTyping.LowerSourceParser P11.FixedTyping.LowerCodeWords
open P11.FixedTyping.LowerEncodedMarkers P11.FixedTyping.LowerPhysicalCuts
open P11.FixedTyping.LowerPhysicalExchange

set_option maxRecDepth 4096

private def u : FreeMonoid Nat := ofList [0]
private def v : FreeMonoid Nat := ofList [1]
private def a := u^3*v
private def b := v*u^3
private def xi := ofList [1]

private theorem u_v_notCommute : ¬ Commute u v := by
  intro h
  have he : ([0,1] : List Nat) = [1,0] := congrArg FreeMonoid.toList h.eq
  cases he

private theorem good : Primitive a ∧ a ≠ b ∧ a.length = b.length :=
  long_blocks (u := u) (v := v)
    (fun h => Nat.one_ne_zero (congrArg FreeMonoid.length h))
    (fun h => Nat.one_ne_zero (congrArg FreeMonoid.length h)) u_v_notCommute (by decide)

-- At a right cut on a block boundary the last included symbol
-- belongs to the preceding block. No phantom block is needed.
example : Nonempty (Layout (width a xi) [.leaf,.full] 1 (2*width a xi)) :=
  layout_of_two_tokens (o := offset a xi) (by decide) (by decide)
    ⟨0, by decide, by decide⟩

private def fx : List Letter := [.full,.leaf,.leaf,.full]
private def fy : List Letter := [.reduced,.leaf,.reduced]

example : WordDist (encodedLang a b xi 1) (encode a b xi fx) (encode a b xi fy) := by
  apply encodedLang_substitutable good.1 (by decide) good.2.2 good.2.1
    (l := 1) (r := 1)
  · exact ⟨fx,.full .leaf .leaf,by simp⟩
  · exact ⟨fy,.reduce .leaf,by simp⟩
