import P13.ForestGreenStability
import Mathlib.Data.Finset.Max

/-! Outer factorization step: the shortest suffix in the target
J-class is a leading letter followed by either an empty interval
or a strictly higher J-value. Repeating the cut covers the original
word with such blocks and one possible higher-valued prefix. -/
namespace P13.OneHole.ForestGreen

variable {M : Type*} [Monoid M]

def StrictAbove (a b : M) : Prop := LeJ a b ∧ ¬LeJ b a

theorem leJ_refl (a : M) : LeJ a a := ⟨1,1,by simp⟩

theorem subinterval_leJ (w : ℕ→ℕ→M) (L R : ℕ)
    (hMul : ∀ i j k,L ≤ i → i < j → j < k → k ≤ R → w i k = w i j*w j k)
    {i j l r : ℕ} (hi : L ≤ i) (hl : i ≤ l) (hm : l < r) (hr : r ≤ j) (hj : j ≤ R) :
    LeJ (w i j) (w l r) := by
  rcases lt_or_eq_of_le hl with hL|rfl <;> rcases lt_or_eq_of_le hr with hR|rfl
  · refine ⟨w i l,w r j,?_⟩
    rw [hMul i r j hi (hL.trans hm) hR hj,hMul i l r hi hL hm (hR.le.trans hj)]
  · refine left_leJ ⟨w i l,?_⟩
    exact hMul i l r hi hL hm hj
  · refine right_leJ ⟨w r j,?_⟩
    exact hMul i r j hi hm hR hj
  · exact leJ_refl _

theorem shortest_J_suffix (w : ℕ→ℕ→M) (a : M) {L R : ℕ} (hL : L < R)
    (hUp : ∀ i j,L ≤ i → i < j → j ≤ R → LeJ a (w i j))
    (hSame : LeJ (w L R) a) :
    ∃ i, L ≤ i ∧ i < R ∧ SameJ (w i R) a ∧
      ∀ j, i < j → j < R → StrictAbove a (w j R) := by
  classical
  let P := (Finset.Ico L R).filter (fun i => LeJ (w i R) a)
  have hP : P.Nonempty :=
    ⟨L,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,hL⟩,hSame⟩⟩
  let i := P.max' hP
  have hi := Finset.mem_filter.mp (Finset.max'_mem P hP)
  have h := Finset.mem_Ico.mp hi.1
  refine ⟨i,h.1,h.2,⟨hi.2,hUp i R h.1 h.2 le_rfl⟩,fun j hJ hR => ⟨hUp j R (h.1.trans hJ.le) hR le_rfl,?_⟩⟩
  intro hj
  have hjP : j∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.1.trans hJ.le,hR⟩,hj⟩
  exact (not_le_of_gt hJ) (Finset.le_max' P j hjP)

inductive JSuffixDecomposition (w : ℕ→ℕ→M) (a : M) (L : ℕ) : ℕ→Prop
  | base {i : ℕ} (hle : L ≤ i) (hHigher : L < i → StrictAbove a (w L i)) :
      JSuffixDecomposition w a L i
  | snoc {i j : ℕ} (hPrefix : JSuffixDecomposition w a L i) (h : i < j)
      (hSame : SameJ (w i j) a)
      (hAfter : i+1 < j → StrictAbove a (w (i+1) j)) :
      JSuffixDecomposition w a L j

theorem decompose_J_suffixes (w : ℕ→ℕ→M) (a : M) {L R : ℕ} (hLR : L ≤ R)
    (hUp : ∀ i j,L ≤ i → i < j → j ≤ R → LeJ a (w i j)) :
    JSuffixDecomposition w a L R := by
  classical
  generalize hm : R-L = k
  induction k using Nat.strong_induction_on generalizing R with
  | h k ih =>
    by_cases hh : L = R
    · subst R
      exact .base le_rfl (fun h => (lt_irrefl _ h).elim)
    have hlt : L < R := lt_of_le_of_ne hLR hh
    by_cases he : LeJ (w L R) a
    · obtain ⟨i,hi,hiR,hiJ,hAfter⟩ := shortest_J_suffix w a hlt hUp he
      have hP := ih (i-L) (by omega) hi
        (fun l r h₁ h₂ h₃ => hUp l r h₁ h₂ (h₃.trans hiR.le)) rfl
      exact .snoc hP hiR hiJ (fun hh => hAfter (i+1) (by omega) hh)
    · exact .base hLR (fun h => ⟨hUp L R le_rfl h le_rfl,he⟩)

theorem decompose_from_root (w : ℕ→ℕ→M) {L R : ℕ} (hLR : L < R)
    (hMul : ∀ i j k,L ≤ i → i < j → j < k → k ≤ R → w i k = w i j*w j k) :
    JSuffixDecomposition w (w L R) L R :=
  decompose_J_suffixes _ _ hLR.le
    (fun _ _ hi hlt hj => subinterval_leJ w L R hMul le_rfl hi hlt hj le_rfl)

end P13.OneHole.ForestGreen
