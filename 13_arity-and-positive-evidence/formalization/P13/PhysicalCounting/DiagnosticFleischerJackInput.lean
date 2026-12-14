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


/-- A precisely addressed result bit in the physical payload is obtained
from the local Fleischer--Jack emission plan, not a stored table. -/
theorem fleischer_jack_payload_bit {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool)
    (p : Fin (n*n+1)) (a : Fin (m*n+2)) (j : Fin (tableBitWidth (n*n+1))) :
    let F := tableFooterOf (show 0<n*n+1 by omega) (FleischerJack.table d q₀ final)
    streamBit (footerInput F) ((p.val*(m*n+2)+a.val)*tableBitWidth (n*n+1)+j.val) =
      (FleischerJack.emitAt d q₀ final (finProdFinEquiv (p,a))).val.testBit j.val := by
  dsimp only
  rw [FleischerJack.emit_at_cell]
  exact (table_footer_dense_prefix (by omega) (FleischerJack.table d q₀ final)).bit p a j

theorem fleischer_jack_footer_length_le {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) :
    (encodeTableFooter (tableFooterOf (by omega : 0<n*n+1) (FleischerJack.table d q₀ final))).length
      ≤ 6*(n+m+2)^6 := by
  let B := n+m+2
  have hn : n+1≤B := by dsimp [B]; omega
  have hm : m+2≤B := by dsimp [B]; omega
  have hV : n*n+1≤B^2 := by
    have h : n*n+1≤(n+1)*(n+1) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    simpa only [pow_two] using h.trans (Nat.mul_le_mul hn hn)
  have hA : m*n+2≤B^2 := by
    have h : m*n+2≤(m+2)*(n+1) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    simpa only [pow_two] using h.trans (Nat.mul_le_mul hm hn)
  have hW := (table_bit_width_le (by omega : 0<n*n+1)).trans hV
  have hMain : (n*n+1)*((m*n+2)*tableBitWidth (n*n+1))≤B^6 := by
    have h := Nat.mul_le_mul hV (Nat.mul_le_mul hA hW)
    rwa [←pow_add,←pow_add] at h
  have hs : B^2≤B^6 := Nat.pow_le_pow_right (by dsimp [B]; omega) (by decide)
  have h3 : 3≤2*B^6 := by
    have h : 2^2≤B^2 := Nat.pow_le_pow_left (by dsimp [B]; omega) _
    have h' := h.trans hs
    omega
  rw [canonical_footer_length]
  change (n*n+1)*((m*n+2)*tableBitWidth (n*n+1))+(n*n+1)+(m*n+2)+tableBitWidth (n*n+1)+3≤6*B^6
  have h1 := hV.trans hs
  have h2 := hA.trans hs
  have hc := hW.trans hs
  omega

/-- The represented input is now linked to the finite-work-tape
`Accepts` predicate. Program, input and work bound are the same as
in the physical binary proof; malformed strings are not assumed here. -/
theorem bounded_canonical_table_test {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (d : Fin n→Fin m→Fin n) :
    let F := tableFooterOf hn d
    Accepts footerMachine (footerInput F) (preparedCap (encodeTableFooter F).length) ↔ TableCondition d :=
  (accepts_iff_unbounded_within _ _ _).trans
    (compiled_blank_footer_test (tableFooterOf hn d) (table_footer_valid hn hm d) d
      (table_footer_dense_prefix hn d))

/-- Padding applies also to a DFA whose initial state is final, so the
finite reduction and blank-start test have no nonfinal-start promise. -/
theorem delayed_fleischer_jack_bounded_test {n m : ℕ} (d : Fin n→Fin m→Fin n)
    (q₀ : Fin n) (final : Fin n→Bool) :
    let target := FleischerJack.table (FleischerJack.delayedTable d q₀)
      (FleischerJack.delayedStart n) (FleischerJack.delayedFinal final)
    let F := tableFooterOf (show 0<(n+1)*(n+1)+1 by omega) target
    Accepts footerMachine (footerInput F) (preparedCap (encodeTableFooter F).length) ↔
      ¬FleischerJack.accepted d q₀ final :=
  (bounded_canonical_table_test (by omega) (by omega) _).trans
    (FleischerJack.delayed_table_condition_iff_empty d q₀ final)

end P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
