import P13.PhysicalCellLookup
import P13.PhysicalCounting.DiagnosticFooterSpans

/-! A checked interface between the footer representation and the
real physical cell reader. The end of the table need not be the end
of the tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P13.Diagnostics.Indexed.TransitionTape

theorem footer_dense_prefix {n m w : ℕ} (h : n≤2^w) (d : Fin n→Fin m→Fin n) (F : TableFooter)
    (hLen : F.payload.length=n*(m*w)) (hData : ∀ i : Fin F.payload.length,
      listInput F.payload i=raw h d (Fin.cast hLen i)) :
    DensePrefix (footerInput F) w d := by
  have hSize : F.payload.length≤(encodeTableFooter F).length := by
    rw [encode_table_footer_prefix]
    simp only [List.length_append]
    omega
  refine ⟨hLen ▸ hSize,?_⟩
  intro p a j
  rw [←transition_address_value p a j]
  let k := address p a j
  let i := Fin.cast hLen.symm k
  have hk : k.val<(encodeTableFooter F).length := (show i.val<F.payload.length from i.isLt).trans_le hSize
  rw [streamBit,dif_pos hk,footer_keeps_bit F i _ rfl,hData]
  rw [show Fin.cast hLen i=k from Fin.ext rfl]
  exact raw_address h d p a j

end P13.Diagnostics.Indexed.PhysicalAdapter
