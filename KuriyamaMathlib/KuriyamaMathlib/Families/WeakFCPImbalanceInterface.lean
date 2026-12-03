import KuriyamaMathlib.Families.WeakFCPMirrorSpine
import KuriyamaMathlib.Core.WordCuts

/-! Shared opposite-context witness interface, independently of its pumping construction. -/
namespace KuriyamaMathlib.WeakFCPWitness
open LeanCfgProject.TCS1
open Letter

theorem powWord_V0 (s : Letter) (hs : s=a ∨ s=b) (n : Nat) :
    powWord s n ∈ V0 := by
  intro t ht
  rw [List.eq_of_mem_replicate ht]
  exact hs

/-- The witness retains the dollar yield and two contexts whose
first hash-delimited blocks impose opposite inequalities. -/
def KYImbalanceWitness {N : Type*} (R : MixedRules N Letter) (I : Set N) : Prop :=
  ∃ (D : N) (x y : Word Letter),
    x∈V ∧ y∈V0 ∧ x++[dollar]++y∈LeastClosedLanguage R D ∧
    (∃ (w z : Word Letter) (m : Nat),
      w∈V0 ∧ z∈V0 ∧ z≠[] ∧ w.count b < w.count a ∧
      ReachingContext R I D (w++[hash]++powWord a m) z) ∧
    (∃ (w z : Word Letter) (m : Nat),
      w∈V0 ∧ z∈V0 ∧ z≠[] ∧ w.count a < w.count b ∧
      ReachingContext R I D (w++[hash]++powWord a m) z)

end KuriyamaMathlib.WeakFCPWitness
