import P13.PhysicalCounting.DiagnosticFooterEncoding
import P13.DiagnosticSupport.FleischerJack

/-! The printed hardness reduction feeds the fixed binary verifier
from a blank tape, on the actual canonical encoding of its table.
The space complexity of producing these bits is a separate claim. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack

theorem fleischer_jack_blank_test {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n)
    (final : Fin n→Bool) (h₀ : final q₀=false) :
    let F := tableFooterOf (show 0<n*n+1 by omega) (FleischerJack.table d q₀ final)
    let N := (encodeTableFooter F).length
    let x := footerInput F
    (∃ as, as.length+1≤configurationCoefficient 2304 5890 footerControl*(N+1)^(1+1+2304) ∧
      Within footerMachine x (preparedCap N) (unboundedStart footerMachine) as ∧
      read (unboundedStep footerMachine x) (unboundedStart footerMachine) as=none) ↔
      ¬ FleischerJack.accepted d q₀ final :=
  (short_blank_standard_table_test (by omega) (by omega) (FleischerJack.table d q₀ final)).trans
    (FleischerJack.table_condition_iff_empty d q₀ final h₀)

theorem canonical_footer_length {n m : ℕ} (hn : 0<n) (d : Fin n→Fin m→Fin n) :
    (encodeTableFooter (tableFooterOf hn d)).length=
      n*(m*tableBitWidth n)+n+m+tableBitWidth n+3 := by
  rw [footer_length]
  simp only [sepWidth,sepAlphabet,sepStates,table_footer_payload_length]
  change n*(m*tableBitWidth n)+1+n+1+m+1+tableBitWidth n=_
  omega

theorem table_bit_width_le {n : ℕ} (hn : 0<n) : tableBitWidth n≤n := by
  refine max_le (by omega) (Length.width_min ?_)
  exact (Nat.sub_le n 1).trans_lt Nat.lt_two_pow_self

end P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
