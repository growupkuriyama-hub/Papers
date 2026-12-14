import P13.ForestCompactPairs
import P13.ForestFiniteHeightFive

namespace P13.OneHole.ForestCut
open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.OneHole.ForestGreen

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

theorem finite_pair_forest_five {n : ℕ} (u : ShorteningTape p n)
    (t : PosWord A→ₙ* T) (hn : 0 < n) :
    GoodTree (fun i j => u.walk t i (j-i)) (5*(Fintype.card T)^2) 0 n := by
  classical
  let M := WithOne (T×T)
  letI : Fintype M := inferInstanceAs (Fintype (Option (T×T)))
  let positive : (T×T) ↪ M := ⟨fun a => (a : WithOne (T×T)),fun _ _ => WithOne.coe_inj.mp⟩
  let K : Finset M := Finset.univ.map positive
  have hCard : K.card=(Fintype.card T)^2 := by simp [K,Fintype.card_prod,pow_two]
  have hK (a b : M) (ha : a∈K) (hJ : SameJ a b) : b∈K := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy⟩ := positive_J_closed x hJ
    exact Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy.symm⟩
  let V (i j : ℕ) : M :=
    if h : i<j ∧ j≤n then (Classical.choose (positive_cut_value u t h.1 h.2) : T×T) else 1
  have hWalk (i j : ℕ) (hi : i<j) (hj : j≤n) : pairCompact (V i j)=u.walk t i (j-i) := by
    simp only [V,dif_pos (And.intro hi hj),pairCompact_coe]
    exact Classical.choose_spec (positive_cut_value u t hi hj)
  have hMem (i j : ℕ) (hi : i<j) (hj : j≤n) : V i j∈K := by
    refine Finset.mem_map.mpr ⟨Classical.choose (positive_cut_value u t hi hj),Finset.mem_univ _,?_⟩
    simp only [V,dif_pos (And.intro hi hj),positive]
    rfl
  have hMul (i j k : ℕ) (hi : i<j) (hj : j<k) (hk : k≤n) : V i k=V i j*V j k := by
    apply pairCompact_injective
    rw [map_mul,hWalk i k (hi.trans hj) hk,hWalk i j hi (hj.le.trans hk),hWalk j k hj hk]
    exact u.walk_splits t hi.le hj.le
  have H := finite_forest_allowed_five V K hK hn (fun i j _ => hMem i j) (fun i j k _ => hMul i j k)
  have H' : OrderedTree V (5*(Fintype.card T)^2) 0 n := by
    have hInc : (upperSet (V 0 n) ∩ K).card≤(Fintype.card T)^2 := by
      rw [←hCard]
      exact Finset.card_le_card Finset.inter_subset_right
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_left 5 hInc)
    rw [hd]
    exact H.raiseBy d
  exact tree_to_GoodTree (congr_inside (H'.map_value pairCompact.toMulHom) (fun i j _ hi hj => hWalk i j hi hj))

end P13.OneHole.ForestCut
