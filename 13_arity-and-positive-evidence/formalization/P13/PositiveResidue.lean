import P13.OneHolePowers
import P11.LocalPeriodPositiveRepresentative

/-! Use the actual least positive return (or infinity). The
replacement never grows and always has a positive exponent. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.LocalPeriod

variable {A : Type*}

theorem positive_residue_cutoff {L : Set (Word A)} (a : PosWord A)
    {n : ℕ} (hn : 0<n) :
    ∃ j : ℕ, 0<j ∧ (j : WithTop ℕ)≤min (n : WithTop ℕ) (period L a) ∧
      WordDist L (a.val^n) (a.val^j) := by
  classical
  unfold period
  split
  · rename_i h
    let d := Nat.find h
    let j := (n-1)%d
    let k := (n-1)/d
    have hd : 0<d := (Nat.find_spec h).1
    have hp : WordDist L a.val (a.val^(1+d)) := (Nat.find_spec h).2
    have hN : j+1+d*k=n := by
      have h := Nat.mod_add_div (n-1) d
      change j+d*k=n-1 at h
      omega
    have hJ : j<d := Nat.mod_lt _ hd
    have hJN : j+1≤n := by omega
    have hJD : j+1≤d := by omega
    refine ⟨j+1,Nat.succ_pos _,le_min (WithTop.coe_le_coe.mpr hJN)
      (WithTop.coe_le_coe.mpr hJD),?_⟩
    have hd := (periodic_add_mul hp k j).symm
    rwa [hN] at hd
  · exact ⟨n,hn,le_min le_rfl le_top,WordDist.refl _⟩

theorem positive_residue_keeps_type {M : Type*} [Monoid M] (s : Word A →* M)
    {L : Set (Word A)} (a : PosWord A) (idem : s a.val*s a.val=s a.val)
    {n : ℕ} (hn : 0<n) :
    ∃ j : ℕ, 0<j ∧ (j : WithTop ℕ)≤min (n : WithTop ℕ) (period L a) ∧
      WordDist L (a.val^n) (a.val^j) ∧ s (a.val^j)=s (a.val^n) := by
  obtain ⟨j,hj,hle,hd⟩ := positive_residue_cutoff a hn (L:=L)
  have hPos (k : ℕ) (hk : 0<k) : s (a.val^k)=s a.val := by
    rw [map_pow]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    induction i with
    | zero => exact pow_one _
    | succ i ih => rw [pow_succ,ih (Nat.succ_pos _),idem]
  exact ⟨j,hj,hle,hd,(hPos _ hj).trans (hPos _ hn).symm⟩

end P13.OneHole
