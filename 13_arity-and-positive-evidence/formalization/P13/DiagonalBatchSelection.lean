import P13.DiagonalBatchLayout

/-! Select the short half of actual complete batches in the final
copy lot. Selection is by full interval width, not by the width
of only the changed nodes. -/
namespace P13.OneHole

theorem retain_bounded_batches (q : ℕ→ℕ) {N U left m gap : ℕ} (hm : 0<m)
    (hGap : ∀ i, i+1<N → q i+gap≤q (i+1))
    (hRange : ∀ i<N, left≤q i ∧ q i≤left+U) (hSize : m+2≤N) :
    let k := N/(m+2)
    ∃ xs : List ℕ, xs.Sublist (List.range k) ∧ k≤2*xs.length ∧
      N≤(m+2)*(2*xs.length+1) ∧
      (∀ v∈xs, batchHi q m gap v-batchLo q m gap v≤2*(U/k+1)) := by
  let k := N/(m+2)
  let bs := List.range k
  let lo := batchLo q m gap
  let hi := batchHi q m gap
  let width := fun x => hi x-lo x
  have hk : 0<k := Nat.div_pos hSize (by omega)
  have hEnds (v : ℕ) (hv : v∈bs) : left≤lo v ∧ lo v≤hi v ∧ hi v≤left+U := by
    have hh := List.mem_range.mp hv
    have he : v*(m+2)+m+1<N := by
      have h := (Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt hh)).trans (Nat.div_mul_le_self N (m+2))
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨hL,hR,_,hSpan,_⟩ := full_batch_positions q hm hGap hh
    refine ⟨(hRange _ (by omega)).1.trans hL,?_,hR.trans (hRange _ he).2⟩
    change lo v≤hi v
    unfold lo hi batchLo batchHi
    have hMon := accumulated_spacing q hGap (i:=v*(m+2)+1) (m-1) (by omega)
    rw [show v*(m+2)+1+(m-1)=v*(m+2)+m by omega] at hMon
    omega
  have hOrd : bs.Pairwise (fun i j => hi i≤lo j) :=
    List.pairwise_lt_range.imp_of_mem (fun {_ j} _ hj h => full_batch_disjoint q hm hGap h (List.mem_range.mp hj))
  have hSum := disjoint_width_sum lo hi left (left+U) bs (Nat.le_add_right _ _) hOrd hEnds
  rw [Nat.add_sub_cancel_left] at hSum
  change (bs.map width).sum≤U at hSum
  have havg : (bs.map width).sum≤bs.length*(U/k+1) := by
    have h : U%k+k*(U/k)=U := Nat.mod_add_div U k
    have hh : U%k<k := Nat.mod_lt U hk
    have hLen : bs.length=k := List.length_range
    rw [hLen]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨xs,hSub,hLen,hB⟩ := retain_short_half width bs (U/k+1) (Nat.succ_pos _) havg
  have hX : k≤2*xs.length := by simpa only [bs,List.length_range] using hLen
  have hN : N≤(m+2)*(2*xs.length+1) := by
    have h := Nat.mod_add_div N (m+2)
    have hh := Nat.mod_lt N (by omega : 0<m+2)
    have hZ : (m+2)*k≤(m+2)*(2*xs.length) := Nat.mul_le_mul_left _ hX
    rw [Nat.mul_add,Nat.mul_one]
    change N%(m+2)+(m+2)*k=N at h
    omega
  exact ⟨xs,hSub,hX,hN,hB⟩

end P13.OneHole
