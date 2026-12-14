import P13.PhysicalCounting.DiagnosticBlankTest

/-! Each positive-dimensional transformation table has a concrete,
canonical input for the fixed blank-start verifier. This supplies the
representation hypothesis; it does not assert malformed-input rejection. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack

def tableBitWidth (n : ℕ) : ℕ := max 1 (Length.width (n-1))

theorem table_bit_width_fits {n : ℕ} (hn : 0<n) : n≤2^tableBitWidth n := by
  have hs := (Length.fits_width (n-1)).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right 1 (Length.width (n-1))))
  change n-1<2^tableBitWidth n at hs
  omega

def tableFooterOf {n m : ℕ} (hn : 0<n) (d : Fin n→Fin m→Fin n) : TableFooter :=
  ⟨n,m,tableBitWidth n,List.ofFn (raw (table_bit_width_fits hn) d)⟩

theorem table_footer_payload_length {n m : ℕ} (hn : 0<n) (d : Fin n→Fin m→Fin n) :
    (tableFooterOf hn d).payload.length=n*(m*tableBitWidth n) := List.length_ofFn

theorem table_footer_valid {n m : ℕ} (hn : 0<n) (hm : 0<m) (d : Fin n→Fin m→Fin n) :
    ValidFooter (tableFooterOf hn d) := by
  have hw : 0<tableBitWidth n := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hLen := table_footer_payload_length hn d
  have ht : n-1≤(tableFooterOf hn d).payload.length := by
    rw [hLen]
    exact (Nat.sub_le n 1).trans (Nat.le_mul_of_pos_right n (Nat.mul_pos hm hw))
  have hWidth : Length.width (n-1)≤Length.width (tableFooterOf hn d).payload.length :=
    Length.width_min (ht.trans_lt (Length.fits_width _))
  refine ⟨hn,hm,hw,hLen,le_max_right ..,?_⟩
  exact max_le (Nat.le_add_left _ _) (hWidth.trans (Nat.le_succ _))

theorem table_footer_dense_prefix {n m : ℕ} (hn : 0<n) (d : Fin n→Fin m→Fin n) :
    DensePrefix (footerInput (tableFooterOf hn d)) (tableBitWidth n) d := by
  apply footer_dense_prefix (table_bit_width_fits hn) d _ (table_footer_payload_length hn d)
  intro i
  change ((List.ofFn (raw (table_bit_width_fits hn) d))[i.val]?).getD false =
    raw (table_bit_width_fits hn) d (Fin.cast (table_footer_payload_length hn d) i)
  have hi : i.val<(List.ofFn (raw (table_bit_width_fits hn) d)).length := i.isLt
  rw [List.getElem?_eq_getElem hi,List.getElem_ofFn]
  rfl

theorem short_blank_standard_table_test {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (d : Fin n→Fin m→Fin n) :
    let F := tableFooterOf hn d
    let N := (encodeTableFooter F).length
    let x := footerInput F
    (∃ as, as.length+1≤configurationCoefficient 2304 5890 footerControl*(N+1)^(1+1+2304) ∧
      Within footerMachine x (preparedCap N) (unboundedStart footerMachine) as ∧
      read (unboundedStep footerMachine x) (unboundedStart footerMachine) as=none) ↔ TableCondition d :=
  short_blank_footer_test (tableFooterOf hn d) (table_footer_valid hn hm d) d (table_footer_dense_prefix hn d)

end P13.Diagnostics.Indexed.PhysicalAdapter.DiagnosticColumns
