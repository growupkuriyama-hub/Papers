import P13.DiagonalSourceSites
import P11.SentinelSpacing

/-! Choose the least distance of any actual pair, by selecting
indices rather than only their numerical positions. Its bound
uses the width of the final lot after translating the origin. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG

variable {A N : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}

private theorem orderedPairs_at {B : Type*} (xs : List B) (i j : ℕ)
    (hi : i<xs.length) (hj : j<xs.length) (h : i<j) :
    (xs[i],xs[j])∈orderedPairs xs := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨xs[j]'(by simp only [List.length_cons] at hj; omega),
          List.getElem_mem _,rfl⟩
      | succ i =>
        apply List.mem_append_right
        exact ih i j (by simp only [List.length_cons] at hi; omega)
          (by simp only [List.length_cons] at hj; omega) (by omega)

theorem DiagonalSites.least_gap {a : PosWord A} {pre : List A} {R U : ℕ}
    (g : DiagonalSites p a pre R U) (hMany : 2≤g.frames.length) :
    ∃ d, g.width≤d ∧ (g.frames.length-1)*d<U+1 ∧
      (∃ i j : Fin g.frames.length, i<j ∧ g.q j-g.q i=d) ∧
      ∀ i j : Fin g.frames.length, i<j → d≤g.q j-g.q i := by
  let n := g.frames.length
  let inds := List.finRange n
  let qs := inds.map (fun i => g.q i-2*U)
  have hOrder : inds.Pairwise (·<·) := List.pairwise_lt_finRange n
  have hLength : qs.length=n := by simp [qs,inds]
  have hTrans (i j : Fin n) (h : i<j) : g.q j-2*U-(g.q i-2*U)=g.q j-g.q i := by
    have hi := (g.hFit i).1
    have hj := (g.hFit j).1
    omega
  have hStrict : qs.Pairwise (·<·) := by
    apply List.pairwise_map.mpr
    exact hOrder.imp (fun {i j} hij => by
      have hi := (g.hFit i).1
      have h := g.hStrict hij
      omega)
  obtain ⟨d,hd,_,hMin⟩ :=
    exists_minimum_distance hStrict (by rw [hLength]; exact hMany)
  have hDiameter : (qs.length-1)*d<U+1 := diameter_lower (Nat.succ_pos _) hStrict
    (fun v hv => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      have h := (g.hFit i).2
      omega) hMin
  rw [hLength] at hDiameter
  obtain ⟨⟨x,y⟩,hPair,hDiff⟩ := List.mem_map.mp hd
  have hp := hPair
  change (x,y)∈orderedPairs (inds.map (fun i => g.q i-2*U)) at hp
  rw [orderedPairs_map] at hp
  obtain ⟨⟨i,j⟩,hij,hEq⟩ := List.mem_map.mp hp
  cases hEq
  have hi := orderedPairs_rel hOrder hij
  change g.q j-2*U-(g.q i-2*U)=d at hDiff
  rw [hTrans i j hi] at hDiff
  have hLower := g.hSep i j hi
  refine ⟨d,by omega,hDiameter,⟨i,j,hi,hDiff⟩,?_⟩
  intro x y hxy
  have hx : x.val < inds.length := by simpa only [inds,List.length_finRange] using x.isLt
  have hy : y.val < inds.length := by simpa only [inds,List.length_finRange] using y.isLt
  have hh : (x,y)∈orderedPairs inds := by
    simpa only [inds,List.getElem_finRange] using orderedPairs_at inds x.val y.val hx hy hxy
  have hp : (g.q x-2*U,g.q y-2*U)∈orderedPairs qs := by
    dsimp only [qs]; rw [orderedPairs_map]
    exact List.mem_map.mpr ⟨(x,y),hh,rfl⟩
  have hv := hMin _ (pair_gap_mem hp)
  rwa [hTrans x y hxy] at hv

end P13.OneHole
