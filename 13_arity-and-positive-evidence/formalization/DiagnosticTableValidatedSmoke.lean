import P13.PhysicalCounting.DiagnosticTableValidated

open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open TwoTrack

-- Three two-bit cells, with values 0, 1, 3. The dimensions and both
-- width bounds are valid, but the last value is not a state.
private def badLast : TableFooter := ⟨3,1,2,[false,false,true,false,true,true]⟩
private theorem badLast_header : ValidFooter badLast := by
  refine ⟨by decide,by decide,by decide,rfl,?_ ,?_⟩
  · exact Length.width_min (show 2<(2:ℕ)^2 by decide)
  · have h : Length.width 6≠0 := by
      intro h
      have hFits := Length.fits_width 6
      rw [h] at hFits
      omega
    change 2≤Length.width 6+1
    omega

example : ¬ Accepts validatedFooterMachine (footerInput badLast) (preparedCap (encodeTableFooter badLast).length) := by
  apply validated_footer_rejects_bad_cell
  intro h
  have hBad := h (⟨2,by decide⟩ : Fin badLast.states) (⟨0,by decide⟩ : Fin badLast.alphabet)
  change 3<3 at hBad
  omega

example : ValidFooter badLast := badLast_header
#check @validated_footer_exact
