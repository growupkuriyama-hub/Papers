import P13.PhysicalRawEdgeBudget
import P13.IndexedDiagnosticMembership

/-! A common logarithmic numeric bank width for the physical edge
oracle and the counting registers. This is a capacity result, not
yet a blank-tape initialization procedure. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph.Stream.Config
open P13.Diagnostics.Indexed

def diagnosticRegisterWidth (ell : ℕ) : ℕ := 9*(ell+2)+4

theorem table_dimensions_bound {n m w ell : ℕ} (hn : 0<n) (hm : 0<m) (hw : 0<w)
    (h : n*(m*w)<2^ell) : n+m+2≤2^(ell+2) := by
  have hN : n≤n*(m*w) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hw)
  have hM : m≤n*(m*w) :=
    (Nat.le_mul_of_pos_right m hw).trans (Nat.le_mul_of_pos_left _ hn)
  rw [pow_add]
  change n+m+2≤2^ell*4
  omega

theorem diagnostic_numeric_capacity {n m w ell : ℕ} (hn : 0<n) (hm : 0<m) (hw : 0<w)
    (h : n*(m*w)<2^ell) :
    vertexWidth n m (n^2-1)<2^diagnosticRegisterWidth ell ∧
      n*(m*w)<2^diagnosticRegisterWidth ell := by
  have hDim := table_dimensions_bound hn hm hw h
  have hV : vertexWidth n m (n^2-1)≤5*(2^(ell+2))^9 :=
    (vertexWidth_bound n m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDim 9))
  rw [←pow_mul,Nat.mul_comm (ell+2) 9] at hV
  constructor
  · refine hV.trans_lt ?_
    rw [diagnosticRegisterWidth,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 5<2^4) (Nat.two_pow_pos _) |>.trans_le (by
      rw [Nat.mul_comm])
  · exact h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold diagnosticRegisterWidth; omega))

end P13.Diagnostics.Indexed.PhysicalAdapter
