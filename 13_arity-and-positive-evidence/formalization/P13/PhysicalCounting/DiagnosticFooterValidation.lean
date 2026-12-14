import P13.PhysicalCounting.DiagnosticFooterEncoding

/-! Complete mathematical validation of the table representation.
The physical validator must implement these tests; a well-shaped
payload alone does not ensure that every cell names a state. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.TransitionTape

theorem input_block_bit {N : ℕ} (x : Fin N→Bool) (pos w j : ℕ) (hj : j<w) :
    (inputBlock x pos w).testBit j=streamBit x (pos+j) := by
  induction w generalizing pos j with
  | zero => omega
  | succ w ih =>
    let a := if streamBit x pos then 1 else 0
    let b := inputBlock x (pos+1) w
    have hb : a<2 := by unfold a; split <;> omega
    change (a+2*b).testBit j=_
    cases j with
    | zero =>
      rw [Nat.add_zero,Nat.testBit_zero]
      have he : (a+2*b)%2=a := by omega
      rw [he]
      by_cases h : streamBit x pos=true <;> simp [a,h]
    | succ j =>
      rw [Nat.testBit_succ,show (a+2*b)/2=b by omega,
        show pos+(j+1)=pos+1+j by omega]
      exact ih _ _ (by omega)

def FooterCellsInRange (F : TableFooter) : Prop :=
  ∀ (p : Fin F.states) (a : Fin F.alphabet),
    inputBlock (footerInput F) ((p.val*F.alphabet+a.val)*F.bits) F.bits < F.states

instance (F : TableFooter) : Decidable (FooterCellsInRange F) := by
  unfold FooterCellsInRange
  infer_instance

def decodedCells (F : TableFooter) (h : FooterCellsInRange F) :
    Fin F.states→Fin F.alphabet→Fin F.states :=
  fun p a => ⟨inputBlock (footerInput F) ((p.val*F.alphabet+a.val)*F.bits) F.bits,h p a⟩

theorem decoded_cells_prefix (F : TableFooter) (hv : ValidFooter F) (h : FooterCellsInRange F) :
    DensePrefix (footerInput F) F.bits (decodedCells F h) := by
  have hLen : F.payload.length≤(encodeTableFooter F).length := by
    rw [encode_table_footer_prefix]
    simp only [List.length_append]
    omega
  refine ⟨hv.2.2.2.1 ▸ hLen,?_⟩
  intro p a j
  exact (input_block_bit _ _ _ _ j.isLt).symm

theorem footer_cells_in_range_iff (F : TableFooter) (hv : ValidFooter F) :
    FooterCellsInRange F ↔ ∃ d : Fin F.states→Fin F.alphabet→Fin F.states,
      DensePrefix (footerInput F) F.bits d := by
  refine ⟨fun h => ⟨decodedCells F h,decoded_cells_prefix F hv h⟩,?_⟩
  rintro ⟨d,hd⟩ p a
  rw [hd.cell (valid_footer_fits hv) p a]
  exact (d p a).isLt

def validateFooterTable (x : List Bool) : Option TableFooter := do
  let F ← decodeTableFooter x
  if FooterCellsInRange F then some F else none

theorem validate_footer_table_iff (x : List Bool) (F : TableFooter) :
    validateFooterTable x=some F ↔ encodeTableFooter F=x ∧ ValidFooter F ∧
      ∃ d : Fin F.states→Fin F.alphabet→Fin F.states, DensePrefix (footerInput F) F.bits d := by
  cases he : decodeTableFooter x with
  | none =>
    constructor
    · simp [validateFooterTable,he]
    · rintro ⟨hEnc,hv,_⟩
      have h := (decode_table_footer_iff x F).mpr ⟨hEnc,hv⟩
      simp [he] at h
  | some G =>
    obtain ⟨hEnc,hv⟩ := (decode_table_footer_iff x G).mp he
    constructor
    · intro h
      by_cases hc : FooterCellsInRange G
      · have hFG : G=F := by simpa [validateFooterTable,he,hc] using h
        subst G
        exact ⟨hEnc,hv,(footer_cells_in_range_iff F hv).mp hc⟩
      · simp [validateFooterTable,he,hc] at h
    · rintro ⟨hF,hvF,hT⟩
      have hFG : G=F := Option.some.inj (he.symm.trans ((decode_table_footer_iff x F).mpr ⟨hF,hvF⟩))
      subst G
      simp [validateFooterTable,he,(footer_cells_in_range_iff F hv).mpr hT]

end P13.Diagnostics.Indexed.PhysicalAdapter
