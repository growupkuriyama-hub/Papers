import P13.PhysicalInitialize.TwoTrackRowStride
import P13.PhysicalInitialize.TwoTrackInputLength
import P13.PhysicalInitialize.TwoTrackRegister

/-! Initialization for the two columns consumed by the row-wise ALU.
Every newly allocated row physically receives a zero scratch bit as
well as the length bit. The output row layout is not a postprocessed
description of the original tape. -/
namespace P11.Complexity.WorkTape.TwoTrack.RowStride

open P11.FixedTyping.LabelledGraph
open Counter (Bits marker payload value)

theorem rows_of_bits {t : ℕ → Symbol} {j : ℕ} {w : List Bool} (h : Bits t j w) :
    Register.Rows (spread t) (2*j) (w.map (fun x => (x,false))) := by
  induction h with
  | nil => exact .nil _
  | @cons j a w ha _ ih =>
    refine .cons (by rw [spread_first,ha]) ?_ ?_
    · rw [spread_second,ha]
      rfl
    · rw [show 2*j+2=2*(j+1) by omega]
      exact ih

/-- Exact output of the bounded binary two-column loader. The head is
back at zero; the ALU's left delimiter is the second copy at cell one.
The first row starts at cell two. Both sides use the same layout. -/
theorem compiled_bank {n : ℕ} (input : Fin n → Bool) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w : List Bool),
      as.length≤16*(n*(2*Length.width n+4)+3) ∧
      Within (compile (widen Length.program)) input (4*Length.width n+7)
        (unboundedStart (compile (widen Length.program))) as ∧
      read (unboundedStep (compile (widen Length.program)) input)
        (unboundedStart (compile (widen Length.program))) as =
          TwoTrack.encode (encode (Length.live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 u)) ∧
      spread u 1=marker ∧
      Register.Rows (spread u) 2 (w.map (fun x => (x,false))) ∧
      spread u (2+2*w.length)=marker ∧
      (∀ p, 2+2*w.length+1<p → spread u p=blank) ∧
      value w=n ∧ w.length=Length.width n := by
  obtain ⟨f,u,w,hf,hr,hl,hframe,hv,hcan,_⟩ :=
    Length.source_input_length input (Length.width n) (Length.fits_width n)
  have hw := Length.canonical_exact_width hcan
  rw [hv] at hw
  let as := List.replicate f (0 : Fin 1)
  have h := (bounded_expand hr.space).expand
  have hx : 2*(2*(Length.width n+1)+1)+1=4*Length.width n+7 := by omega
  refine ⟨expand (expand as),u,w,?_,?_,?_,?_,rows_of_bits hframe.bits,?_,?_,hv,hw⟩
  · simp only [as,Counter.expand_length,List.length_replicate]
    omega
  · simpa only [hx,encode_initial,TwoTrack.encode_initial] using h
  · rw [←TwoTrack.encode_initial,←encode_initial,TwoTrack.read_expand,read_expand]
    exact congrArg (fun p => TwoTrack.encode (encode p)) hr.exec
  · change spread u (2*0+1)=marker
    rw [spread_second,hl]
    rfl
  · rw [show 2+2*w.length=2*(1+w.length) by omega,spread_first,hframe.delimiter]
  · intro p hp
    have hfresh : 1+w.length<p/2 := by omega
    simp only [spread,hframe.fresh _ hfresh]
    split <;> rfl

end P11.Complexity.WorkTape.TwoTrack.RowStride
