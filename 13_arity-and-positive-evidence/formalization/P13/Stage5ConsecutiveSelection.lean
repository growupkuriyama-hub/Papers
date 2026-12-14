import P13.DiagonalBatchLayout

/-! Latest Appendix C.1, Steps 4 and 6: a family of n start positions
gives n-1 elementary pieces. The groups are allowed to meet at a
single boundary, because their parse-change intervals are half-open. -/
namespace P13.OneHole.Stage5

def consecutiveStart (q : ℕ→ℕ) (m j : ℕ) : ℕ := q (j*(m+1))
def consecutiveStop (q : ℕ→ℕ) (m j : ℕ) : ℕ := q ((j+1)*(m+1))

theorem consecutive_end_index {n m j : ℕ} (hj : j<(n-1)/(m+1)) :
    (j+1)*(m+1)<n := by
  have h := (Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt hj)).trans
    (Nat.div_mul_le_self (n-1) (m+1))
  change (j+1)*(m+1)≤n-1 at h
  have hn : 0<n := by
    by_contra! h'
    have he : n=0 := by omega
    simp [he] at hj
  omega

theorem consecutive_groups_disjoint (q : ℕ→ℕ) {n m d j k : ℕ}
    (hGap : ∀ i, i+1<n → q i+d≤q (i+1)) (hjk : j<k)
    (hk : k<(n-1)/(m+1)) :
    consecutiveStop q m j≤consecutiveStart q m k := by
  have hIdx := Nat.mul_le_mul_right (m+1) (Nat.succ_le_of_lt hjk)
  have hFit := (Nat.le_add_right (k*(m+1)) (m+1)).trans_lt
    (by simpa only [Nat.succ_mul] using consecutive_end_index hk)
  have h := accumulated_spacing q hGap (i:=(j+1)*(m+1))
    (k*(m+1)-(j+1)*(m+1)) (by rwa [Nat.add_sub_of_le hIdx])
  rw [Nat.add_sub_of_le hIdx] at h
  exact (Nat.le_add_right _ _).trans h

theorem retain_consecutive_half (q : ℕ→ℕ) {n m d left U : ℕ}
    (hGap : ∀ i, i+1<n → q i+d≤q (i+1))
    (hRange : ∀ i<n, left≤q i ∧ q i≤left+U)
    (hSize : m+2≤n) :
    let k := (n-1)/(m+1)
    ∃ xs : List ℕ, xs.Sublist (List.range k) ∧ k≤2*xs.length ∧
      n≤(m+1)*(2*xs.length+1) ∧
      (∀ j∈xs, consecutiveStop q m j-consecutiveStart q m j≤2*(U/k+1)) := by
  let k := (n-1)/(m+1)
  let groups := List.range k
  let lo := consecutiveStart q m
  let hi := consecutiveStop q m
  have hk : 0<k := Nat.div_pos (by omega) (by omega)
  have hEnds (j : ℕ) (hj : j∈groups) : left≤lo j ∧ lo j≤hi j ∧ hi j≤left+U := by
    have hh := consecutive_end_index (List.mem_range.mp hj)
    have hE : j*(m+1)+(m+1)<n := by simpa only [Nat.succ_mul] using hh
    have hMid := accumulated_spacing q hGap (i:=j*(m+1)) (m+1) hE
    rw [←Nat.succ_mul] at hMid
    exact ⟨(hRange _ ((Nat.le_add_right _ _).trans_lt hE)).1,
      (Nat.le_add_right _ _).trans hMid,(hRange _ hh).2⟩
  have hOrd : groups.Pairwise (fun i j => hi i≤lo j) :=
    List.pairwise_lt_range.imp_of_mem (fun {_ j} _ hj hij =>
      consecutive_groups_disjoint q hGap hij (List.mem_range.mp hj))
  have hSum := disjoint_width_sum lo hi left (left+U) groups (Nat.le_add_right _ _) hOrd hEnds
  rw [Nat.add_sub_cancel_left] at hSum
  have havg : (groups.map (fun j => hi j-lo j)).sum≤groups.length*(U/k+1) := by
    have ha := Nat.mod_add_div U k
    have hb := Nat.mod_lt U hk
    rw [List.length_range,Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨xs,hSub,hLen,hWidth⟩ :=
    retain_short_half (fun j => hi j-lo j) groups (U/k+1) (Nat.succ_pos _) havg
  have hCount : k≤2*xs.length := by simpa only [groups,List.length_range] using hLen
  have hn : n≤(m+1)*(2*xs.length+1) := by
    have h := Nat.mod_add_div (n-1) (m+1)
    have hmod := Nat.mod_lt (n-1) (Nat.succ_pos m)
    change (n-1)%(m+1)<m+1 at hmod
    have hmul := Nat.mul_le_mul_left (m+1) hCount
    rw [Nat.mul_add,Nat.mul_one]
    change (n-1)%(m+1)+(m+1)*k=n-1 at h
    omega
  exact ⟨xs,hSub,hCount,hn,hWidth⟩

end P13.OneHole.Stage5
