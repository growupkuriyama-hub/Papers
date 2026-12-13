import P11.LocalPeriodSamePhase

/-! Add one untouched copy to each end of the rounded original site.
The protected margin and skipped wide branch are measured entirely
in the original word. -/
namespace P13.OneHole
open P11.FixedTyping.LocalPeriod

def siteLo (b i : ℕ) : ℕ := i-i%b-b
def siteHi (b e : ℕ) : ℕ := e+padRight b e+b

theorem siteLo_aligned {b i : ℕ} (_hb : 0 < b) :
    siteLo b i % b=0 := by
  have hi := Nat.mod_add_div i b
  have h : i-i%b=b*(i/b) := by omega
  rw [siteLo,h,show b*(i/b)-b=b*(i/b-1) by rw [Nat.mul_sub,Nat.mul_one]]
  exact Nat.mul_mod_right _ _

theorem siteHi_aligned {b e : ℕ} (hb : 0 < b) :
    siteHi b e % b=0 := by
  have hd := Nat.mod_add_div e b
  have he := Nat.mod_lt e hb
  by_cases hz : e%b=0
  · have hf : e=b*(e/b) := by omega
    have h : siteHi b e=b*((e/b)+1) := by
      simp only [siteHi,padRight,hz,Nat.sub_zero,Nat.mod_self,Nat.add_zero,Nat.mul_add,Nat.mul_one]
      omega
    rw [h,Nat.mul_mod_right]
  · have hP : padRight b e=b-e%b := by
      unfold padRight
      exact Nat.mod_eq_of_lt (by omega)
    have h : siteHi b e=b*(e/b+2) := by
      rw [siteHi,hP,Nat.mul_add,Nat.mul_succ,Nat.mul_one]
      omega
    rw [h,Nat.mul_mod_right]

/-- A two-copy margin suffices for rounding and one protected
copy on each side. The protected span is nonempty. -/
theorem site_inside_padded_window {b lower upper i e : ℕ} (hb : 0 < b) (_hie : i ≤ e)
    (hl : lower + 2 * b ≤ i) (hu : e + 2 * b ≤ upper) :
    lower ≤ siteLo b i ∧ siteLo b i < i ∧ e < siteHi b e ∧ siteHi b e ≤ upper := by
  have hL := Nat.mod_lt i hb
  have hP : padRight b e < b := Nat.mod_lt _ hb
  unfold siteLo siteHi
  omega

theorem sites_disjoint_of_buffer {b i e : ℕ} (hb : 0 < b) (h : e + 4 * b ≤ i) :
    siteHi b e ≤ siteLo b i := by
  have hL := Nat.mod_lt i hb
  have hP : padRight b e < b := Nat.mod_lt _ hb
  unfold siteLo siteHi
  omega

theorem site_same_width {b i j w : ℕ} (hb : 0 < b)
    (hi : 2 * b ≤ i) (hj : 2 * b ≤ j) (hPhase : i%b=j%b) :
    siteHi b (i+w)-siteLo b i=siteHi b (j+w)-siteLo b j := by
  have hLeftI := Nat.mod_lt i hb
  have hLeftJ := Nat.mod_lt j hb
  have hRight := padRight_same_phase (n:=w) hPhase
  unfold siteLo siteHi
  omega

end P13.OneHole
