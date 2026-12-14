import P13.WeightedNoRepeatedLabel
import Mathlib.Data.Nat.Log

/-! A finite cell cannot secretly contain an exponentially many
bits integer. A successful derivation of the indicated height
suffices as a bound, even when its expanded tree is huge. -/
namespace P13.WeightedDerivation
open scoped BigOperators
variable {n : ℕ} {rs : Finset (Rule (Fin n))} {g : ℕ}

theorem cost_bound {q : Fin n} {t : Tree rs q} {h : ℕ} (ht : Fits rs h t)
    (lim : ∀ r∈rs,r.literalCost≤g ∧ r.child.length≤g) :
    Tree.cost rs t≤(g+1)^(h+1) := by
  induction ht with
  | @node h r hr sub ht ih =>
    let D := (g+1)^(h+1)
    have hD : 0<D := Nat.pow_pos (Nat.succ_pos _)
    have hGrow : g≤D := by
      unfold D
      rw [pow_succ']
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    have hS : (∑ i, Tree.cost rs (sub i)) ≤ r.child.length*D := by
      calc
        _ ≤ ∑ _ : Fin r.child.length,D := Finset.sum_le_sum fun i _ => ih i
        _ = _ := by simp
    calc
      _ ≤ D+g*D := Nat.add_le_add ((lim r hr).1.trans hGrow)
        (hS.trans (Nat.mul_le_mul_right _ (lim r hr).2))
      _ = _ := by rw [pow_succ',Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem cell_bounded (rs : Finset (Rule (Fin n))) (h : ℕ) (q : Fin n) (v : ℕ)
    (hv : (solve rs h).get q=liftCost v)
    (lim : ∀ r∈rs,r.literalCost≤g ∧ r.child.length≤g) :
    v≤(g+1)^(h+1) := by
  obtain ⟨t,hH,hC⟩ := (fits_iff rs h q v).mp hv.le
  have hMin := solves_fits rs h t hH
  rw [hv] at hMin
  exact (WithTop.coe_le_coe.mp hMin).trans (cost_bound hH lim)

theorem cell_bits (rs : Finset (Rule (Fin n))) (h : ℕ) (q : Fin n) (v : ℕ)
    (hv : (solve rs h).get q=liftCost v)
    (lim : ∀ r∈rs,r.literalCost≤g ∧ r.child.length≤g) {u : ℕ} (hBase : g+1≤2^u) :
    v<2^(u*(h+1)+1) := by
  calc
    _ ≤ (g+1)^(h+1) := cell_bounded rs h q v hv lim
    _ ≤ (2^u)^(h+1) := Nat.pow_le_pow_left hBase _
    _ < _ := by rw [←pow_mul,pow_succ,Nat.mul_two]; exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

end P13.WeightedDerivation
