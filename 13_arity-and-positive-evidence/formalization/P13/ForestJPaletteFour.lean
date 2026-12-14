import P13.ForestThinClass

/-! Joining one J-class of factors by progressively removing
cut colours. This version deliberately retains a conservative
height charge of four per class element; it is not the exact
three-per-element theorem cited by the manuscript. -/
namespace P13.OneHole.ForestGreen

open scoped BigOperators
open P13.OneHole.ForestCut

private theorem _root_.P13.OneHole.ForestCut.OrderedTree.raiseQuad {M : Type*} [Semigroup M]
    {w : ℕ→ℕ→M} {h k i j : ℕ} (H : OrderedTree w h i j) (hk : h≤k) :
    OrderedTree w k i j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact H.raiseBy d

variable {M : Type*} [Monoid M] [Fintype M]

theorem oneJ_palette_forest_four (w : ℕ→ℕ→M) (n : ℕ) (a : M)
    (hJ : ∀ i j,i < j → j ≤ n → SameJ (w i j) a)
    (hMul : ∀ i j k,i < j → j < k → k ≤ n → w i k=w i j*w j k)
    (P : Finset (Finset M)) {i j : ℕ} (hi : i < j) (hj : j ≤ n)
    (hAll : ∀ k,i < k → k < j → colour w k∈P) :
    OrderedTree w (4*∑ X ∈ P,X.card) i j := by
  classical
  induction P using Finset.strongInductionOn generalizing i j
  rename_i P ih
  by_cases hLeaf : j=i+1
  · exact OrderedTree.leaf _ hLeaf
  let label := colour w (i+1)
  have ha : label∈P := hAll _ (by omega) (by omega)
  let B := (Finset.Ioo i j).filter (fun k => colour w k=label)
  have bMem (k : ℕ) : k∈B ↔ i<k ∧ k<j ∧ colour w k=label := by
    simp only [B,Finset.mem_filter,Finset.mem_Ioo,and_assoc]
  have bNon : B.Nonempty := ⟨i+1,(bMem _).mpr ⟨by omega,by omega,rfl⟩⟩
  let r := B.card-1
  have hr : B.card=r+1 := (Nat.sub_add_cancel (Finset.card_pos.mpr bNon)).symm
  let e := B.orderIsoOfFin hr
  let c (k : Fin (r+1)) : ℕ := (e k).val
  have bAt (k : Fin (r+1)) := (bMem (c k)).mp (e k).property
  have hc : StrictMono c := fun x y h => e.strictMono h
  have bWitness {k : ℕ} (hk : k∈B) : ∃ a : Fin (r+1),c a=k := by
    exact ⟨e.symm ⟨k,hk⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let H := 4*∑ X ∈ P.erase label,X.card
  have hCard : 0<label.card :=
    Finset.card_pos.mpr (colour_nonempty w n a hJ (by omega) (by omega))
  have hH : 4*(∑ X ∈ P,X.card)=H+4*label.card := by
    have he := Finset.sum_erase_add P (fun X : Finset M => X.card) ha
    dsimp [H]
    rw [←he,Nat.mul_add]
  have sub {u v : ℕ} (hu : i≤u) (hv : v≤j) (hlt : u<v)
      (hNo : ∀ z,u<z → z<v → z∉B) : OrderedTree w H u v := by
    apply ih _ (Finset.erase_ssubset ha) hlt (hv.trans hj)
    intro z hz hz'
    refine Finset.mem_erase.mpr ⟨?_,hAll z (hu.trans_lt hz) (hz'.trans_le hv)⟩
    intro hSame
    exact hNo z hz hz' ((bMem _).mpr ⟨hu.trans_lt hz,hz'.trans_le hv,hSame⟩)
  have hL := sub (u:=i) (v:=c 0) le_rfl (bAt 0).2.1.le (bAt 0).1 (by
    intro k _ hk hB
    obtain ⟨v,rfl⟩ := bWitness hB
    exact (Nat.not_lt_of_ge (hc.monotone (Fin.zero_le v))) hk)
  have hR := sub (u:=c (Fin.last r)) (v:=j) (bAt _).1.le le_rfl (bAt _).2.1 (by
    intro k hk _ hB
    obtain ⟨v,rfl⟩ := bWitness hB
    exact (Nat.not_lt_of_ge (hc.monotone (Fin.le_last v))) hk)
  have hGap (k : Fin r) : OrderedTree w H (c k.castSucc) (c k.succ) := by
    have hlt : k.castSucc<k.succ := by change k.val<k.val+1; omega
    refine sub (bAt _).1.le (bAt _).2.1.le (hc hlt) ?_
    intro x hx hx' hX
    obtain ⟨v,rfl⟩ := bWitness hX
    have h₁ := hc.lt_iff_lt.mp hx
    have h₂ := hc.lt_iff_lt.mp hx'
    change k.val<v.val at h₁
    change v.val<k.val+1 at h₂
    omega
  rw [hH]
  by_cases h0 : r=0
  · have hCut : (Fin.last r : Fin (r+1))=0 := Fin.ext h0
    rw [hCut] at hR
    exact (OrderedTree.binary (bAt 0).1 (bAt 0).2.1 hL hR).raiseQuad (by omega)
  · have hIntervals (k : Fin (r+1)) : 0 < c k ∧ c k < n := by
      have hk := bAt k
      exact ⟨by omega,hk.2.1.trans_le hj⟩
    have hColors (k : Fin (r+1)) : colour w (c k)=colour w (c 0) :=
      (bAt k).2.2.trans (bAt 0).2.2.symm
    have hMidPos : c 0<c (Fin.last r) := hc (by change 0 < r; omega)
    have ha0 := (bAt 0).2.2
    by_cases hThin : label.card=1
    · have hmid := singleton_colour_middle w n a r H (by omega) hJ hMul c hc hIntervals hColors
        (by rwa [ha0]) hGap
      have first := OrderedTree.binary (bAt 0).1 hMidPos hL.raise hmid
      have last := OrderedTree.binary ((bAt 0).1.trans hMidPos) (bAt _).2.1 first hR.raise.raise
      exact last.raiseQuad (by omega)
    · have hmid := repeated_colour_middle w n a r H (by omega) hJ hMul c hc hIntervals hColors hGap
      rw [ha0] at hmid
      have first := OrderedTree.binary (bAt 0).1 hMidPos (hL.raiseBy (3*label.card)) hmid
      have last := OrderedTree.binary ((bAt 0).1.trans hMidPos) (bAt _).2.1 first
        (hR.raiseBy (3*label.card)).raise
      exact last.raiseQuad (by omega)

theorem oneJ_forest_four (w : ℕ→ℕ→M) (n : ℕ) (a : M) (hn : 0 < n)
    (hJ : ∀ i j,i < j → j ≤ n → SameJ (w i j) a)
    (hMul : ∀ i j k,i < j → j < k → k ≤ n → w i k=w i j*w j k) :
    OrderedTree w (4*(jClass a).card) 0 n := by
  classical
  let P := (Finset.Ioo 0 n).image (colour w)
  have hP (U : Finset M) (hU : U∈P) : ∃ l r,SameJ a l ∧ U=cutClass l r := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
    have hi' := Finset.mem_Ioo.mp hi
    exact ⟨w (i-1) i, w i (i+1), (hJ (i-1) i (by omega) hi'.2.le).symm,rfl⟩
  have h := oneJ_palette_forest_four w n a hJ hMul P hn le_rfl
    (fun k h0 hk => Finset.mem_image.mpr ⟨k,Finset.mem_Ioo.mpr ⟨h0,hk⟩,rfl⟩)
  exact h.raiseQuad (Nat.mul_le_mul_left 4 (cut_palette_charge a P hP))

end P13.OneHole.ForestGreen
