import P13.PhysicalCounting.DiagnosticWidthGuardedTest

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open TwoTrack

private def tooNarrow : TableFooter := ⟨3,1,1,[false,false,false]⟩
private def tooWide : TableFooter := ⟨1,1,5,[false,false,false,false,false]⟩
private def zeroDimension : TableFooter := ⟨1,0,2,[]⟩
private def badLength : TableFooter := ⟨1,1,2,[false]⟩

-- These delimiters and dimensions pass the earlier checks. Each
-- invalid width is rejected by the actual blank-start program.
example : ¬ Accepts widthGuardedFooterMachine (footerInput tooNarrow)
    (preparedCap (encodeTableFooter tooNarrow).length) :=
  width_guarded_rejects_invalid_width tooNarrow (by decide) (by decide) (by decide) rfl (by
    intro h
    have hw : Length.width 2≤1 := h.1
    have ht := (Length.fits_width 2).trans_le (Nat.pow_le_pow_right (by decide) hw)
    change 2<2 at ht
    omega)
example : ¬ Accepts widthGuardedFooterMachine (footerInput tooWide)
    (preparedCap (encodeTableFooter tooWide).length) :=
  width_guarded_rejects_invalid_width tooWide (by decide) (by decide) (by decide) rfl (by
    intro h
    have hw : 5≤Length.width 5+1 := h.2
    have ht := Length.width_min (show 5<(2:ℕ)^3 by decide)
    omega)
example : ¬ Accepts widthGuardedFooterMachine (footerInput zeroDimension)
    (preparedCap (encodeTableFooter zeroDimension).length) :=
  width_guarded_rejects_zero_dimension zeroDimension (.inr (.inl rfl))
example : ¬ Accepts widthGuardedFooterMachine (footerInput badLength)
    (preparedCap (encodeTableFooter badLength).length) :=
  width_guarded_rejects_bad_length badLength (by decide)

-- A width precisely on its lower bound is legal.
private def tight : TableFooter := ⟨2,1,1,[false,true]⟩
example : ValidFooter tight := by
  refine ⟨by decide,by decide,by decide,rfl,?_ ,?_⟩
  · exact Length.width_min (show 1<(2:ℕ)^1 by decide)
  · exact Nat.le_add_left _ _
#check @width_guarded_canonical_test
