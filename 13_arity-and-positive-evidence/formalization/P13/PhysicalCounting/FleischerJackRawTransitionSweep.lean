import P13.PhysicalCounting.FleischerJackRawSourceShape
import P13.PhysicalCounting.DiagnosticCellGate

/-! Use the same physical range sweep on the source's *transition*
prefix. The per-state final flags and the extra unary footer field
cannot be consumed as transition cells. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

private theorem input_block_congr_span {N M : ℕ} (x : Fin N→Bool) (y : Fin M→Bool)
    (p w : ℕ) (h : ∀ j,j<w → streamBit x (p+j)=streamBit y (p+j)) :
    inputBlock x p w=inputBlock y p w := by
  induction w generalizing p with
  | zero => rfl
  | succ w ih =>
    rw [inputBlock,inputBlock,show streamBit x p=streamBit y p from by simpa using h 0 (by omega)]
    have ht := ih (p+1) (fun j hj => by
      rw [show p+1+j=p+(j+1) by omega]
      exact h (j+1) (by omega))
    rw [ht]

theorem raw_source_transition_cells_exact {raw : List Bool} {B : DfaSourceFields}
    (h : parseSourceFields raw=some B) (hm : 0<B.table.alphabet)
    (hShape : B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states) :
    CellsFrom (listInput raw) B.table.states B.table.bits 0 (B.table.states*B.table.alphabet) ↔
      FooterCellsInRange B.table := by
  rw [←(parse_source_iff raw B).mp h]
  let F := B.table
  have hPrefix : F.payload.length≤(encodeTableFooter F).length := by
    rw [encode_table_footer_prefix]
    simp only [List.length_append]
    omega
  have hBits {k : ℕ} (hk : k<F.payload.length) :
      streamBit (listInput (encodeSourceFields B)) k=streamBit (footerInput F) k := by
    have hLeft := hk.trans_le hPrefix
    have hRight : k<(encodeSourceFields B).length := hLeft.trans_le (by
      rw [encodeSourceFields,List.length_append]
      exact Nat.le_add_right ..)
    rw [streamBit,streamBit,dif_pos hRight,dif_pos hLeft]
    change ((encodeTableFooter F ++ _)[k]?).getD false=((encodeTableFooter F)[k]?).getD false
    rw [List.getElem?_append_left hLeft]
  have hEq (k : ℕ) (hk : k<F.states*F.alphabet) :
      inputBlock (listInput (encodeSourceFields B)) (k*F.bits) F.bits=
        inputBlock (footerInput F) (k*F.bits) F.bits := by
    apply input_block_congr_span
    intro j hj
    apply hBits
    have hEnd : (k+1)*F.bits≤(F.states*F.alphabet)*F.bits :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
    have hP : F.payload.length=(F.states*F.alphabet)*F.bits+F.states := by
      simpa only [Nat.mul_assoc,F] using hShape
    rw [Nat.add_mul,Nat.one_mul] at hEnd
    omega
  rw [footer_cells_from_iff _ hm]
  constructor <;> intro hc k hk
  · simp only [Nat.zero_add]
    change inputBlock (footerInput F) (k*F.bits) F.bits<F.states
    rw [←hEq k hk]
    simpa only [Nat.zero_add] using hc k hk
  · simp only [Nat.zero_add]
    change inputBlock (listInput (encodeSourceFields B)) (k*F.bits) F.bits<F.states
    rw [hEq k hk]
    simpa only [Nat.zero_add] using hc k hk

theorem raw_source_sweep_continuation {r : ℕ} (K : Source r 2)
    {raw : List Bool} {B : DfaSourceFields} (h : parseSourceFields raw=some B)
    (hShape : B.table.payload.length=B.table.states*(B.table.alphabet*B.table.bits)+B.table.states)
    (hm : 0<B.table.alphabet) (i : Fin (raw.length+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128))
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (hZ : bankNumbers ws initZero=0)
    (hTemps : ∀ k,WidthTemporary k → bankNumbers ws k=0)
    (hN : bankNumbers ws initN=B.table.states) (hM : bankNumbers ws initM=B.table.alphabet)
    (hW : bankNumbers ws initW=B.table.bits)
    (hCount : B.table.states*B.table.alphabet<2^ws.length) (hFit : B.table.bits<ws.length) :
    let cap := b+1+128*ws.length
    let x := listInput raw
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (j : Fin (raw.length+2)),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      (∀ k,k≠productScratch → bankNumbers zs k=bankNumbers ws k) ∧
      (FooterCellsInRange B.table → j.val=B.table.states*(B.table.alphabet*B.table.bits)+1) ∧
      (BankAccepts (sweepFooterThen K) x cap i b t ↔
        FooterCellsInRange B.table ∧ BankAccepts K x cap j b u) := by
  let x := listInput raw
  have hLen := congrArg List.length ((parse_source_iff raw B).mp h)
  rw [encode_source_fields_length,hShape] at hLen
  have hP : (B.table.states*B.table.alphabet)*B.table.bits≤raw.length := by
    rw [Nat.mul_assoc]
    omega
  obtain ⟨u,zs,j,hD,hZ',hL',hR',hKeep,hPos,hOK⟩ :=
    sweep_footer_then_frame K x i b t ws B.table.states B.table.alphabet B.table.bits
      hL hRows hR hZ hTemps hN hM hW hP hCount hFit
  have he := raw_source_transition_cells_exact h hm hShape
  refine ⟨u,zs,j,hD,hZ',hL',hR',hKeep,?_,hOK.trans (and_congr he Iff.rfl)⟩
  intro hRng
  simpa only [Nat.mul_assoc] using hPos (he.mpr hRng)

end P13.Diagnostics.Indexed.PhysicalAdapter
