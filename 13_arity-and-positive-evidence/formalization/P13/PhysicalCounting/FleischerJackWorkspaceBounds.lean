import P13.PhysicalCounting.FleischerJackDimensions
import P13.PhysicalCounting.FleischerJackSourceInit

/-! All pending read and output dimensions fit in the width already
allocated by the blank DFA source loader. No enlarged bank is
assumed by the transducer's prepared theorem. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open DiagnosticColumns

theorem fj_workspace_bounds {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    let N := (encodeDfaSource d q₀ final).length
    let ell := Length.width N
    let w := diagnosticRegisterWidth ell
    N<2^w ∧ fjStates n<2^w ∧ fjLabels n m<2^w ∧ fjBits n m<2^w ∧
    tableBitWidth n<w ∧ fjWidth n<w := by
  let N := (encodeDfaSource d q₀ final).length
  let ell := Length.width N
  let w := diagnosticRegisterWidth ell
  have hWidth : ell≤w ∧ 6*(ell+2)+3<w := by
    simp [w,diagnosticRegisterWidth]; omega
  have hN : N<2^ell := Length.fits_width N
  have hEnv : N+2≤2^(ell+2) := by
    rw [pow_add]
    have hPos : 0<(2:ℕ)^ell := Nat.two_pow_pos _
    norm_num
    omega
  have hRaw := fj_output_address_envelope d q₀ final (ell+2) hEnv
  have hPay : fjBits n m<2^(6*(ell+2)+3) := by
    have hb : fjBits n m ≤
        (fjNumericEncoding n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final)).length := by
      simp only [fjNumericEncoding,List.length_append,fjNumericPayload,List.length_ofFn]
      omega
    exact hb.trans_lt hRaw
  have hWP : 0<fjWidth n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hAP : 0<fjLabels n m := by unfold fjLabels; omega
  have hSP : 0<fjStates n := by unfold fjStates; omega
  have hbS : fjStates n≤fjBits n m := Nat.le_mul_of_pos_right _ (Nat.mul_pos hAP hWP)
  have hbA : fjLabels n m≤fjBits n m :=
    (Nat.le_mul_of_pos_right _ hWP).trans (Nat.le_mul_of_pos_left _ hSP)
  have hDeep : (2:ℕ)^(6*(ell+2)+3)≤2^w := Nat.pow_le_pow_right (by decide) hWidth.2.le
  have hp : fjBits n m<2^w := hPay.trans_le hDeep
  have hN' : N<2^w := hN.trans_le (Nat.pow_le_pow_right (by decide) hWidth.1)
  have hnN : n≤N := by
    dsimp [N]; rw [dfa_source_length]; omega
  have hiW : tableBitWidth n<w := by
    unfold tableBitWidth
    have hW := Length.width_min ((Nat.sub_le n 1).trans (hnN.trans_lt hN).le |>.lt_of_ne (by
      intro e; have : n<2^ell := hnN.trans_lt hN; omega))
    exact max_lt (by omega) (hW.trans_lt (by omega))
  have hoW : fjWidth n<w := by
    unfold fjWidth tableBitWidth
    have hW := Length.width_min ((Nat.sub_le (fjStates n) 1).trans_lt (hbS.trans_lt hPay))
    exact max_lt (by omega) (hW.trans_lt hWidth.2)
  exact ⟨hN',hbS.trans_lt hp,hbA.trans_lt hp,hp,hiW,hoW⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
