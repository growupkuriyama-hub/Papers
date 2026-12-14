import P13.PhysicalTableRead.TwoTrackMatrixLookup
import P13.PhysicalTableRead.TwoTrackMultiplyAdd

/-! Compute the actual row-major index, rather than assuming it is
already in one column. A bank sized to store the length of the input
matrix also has sufficient width for every data position. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

theorem matrixAddress_le {R K : ℕ} (row : Fin R) (col : Fin K) :
    matrixAddress row col≤R*K := by
  have h := (finProdFinEquiv (row,col)).isLt
  unfold matrixAddress
  omega

/-- From separate row, row-width, and column-plus-one registers, the
fixed binary loop produces the exact absolute input address 1+K*i+j.
The bit width of the whole input matrix suffices for every call.
The counter column is scratch; all columns other than it and the
accumulator are preserved. -/
theorem compiled_matrix_address {C R K : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (m : Fin R → Fin K → Bool) (row : Fin R) (col : Fin K)
    (i : Fin (R*K+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=K) (ha : value (column acc w)=col.val+1)
    (hcap : R*K<2^w.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) w) (hm : tape (b+1+C*w.length)=marker) :
    let D := multiplyAdd zero counter addend acc
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤4*((2*row.val+1)*(4*(C*w.length)+3)) ∧
      Within (compile (drive D)) (flatMatrix m) (2*(b+1+C*w.length)+1)
        (encode (driveStart D 0 i (b+1) tape)) as ∧
      read (unboundedStep (compile (drive D)) (flatMatrix m))
        (encode (driveStart D 0 i (b+1) tape)) as=
          encode (driveStart D 2 i (b+1) u) ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      value (column acc w')=matrixAddress row col ∧
      (∀ p, p≠counter → p≠acc → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  have he : value (column acc w)+value (column counter w)*value (column addend w)=
      matrixAddress row col := by
    rw [ha,hc,hk,matrixAddress_value]
    ring
  have hf : value (column acc w)+value (column counter w)*value (column addend w)<2^w.length := by
    rw [he]
    exact (matrixAddress_le row col).trans_lt hcap
  obtain ⟨as,u,w',ht,hs,hr,hu,hlen,hval,hp,ho⟩ :=
    compiled_multiply_add zero counter addend acc hzc hza hca hac haa (flatMatrix m)
      i b tape w hz hf hl hw hm
  rw [hc] at ht
  exact ⟨as,u,w',ht,hs,hr,hu,hlen,hval.trans he,hp,ho⟩

end P11.Complexity.WorkTape.TwoTrack.Wide
