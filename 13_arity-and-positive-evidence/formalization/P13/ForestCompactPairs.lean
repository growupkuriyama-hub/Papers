import P13.ForestUnconditionalWidth
import P13.ForestHeightBridge

/-! Use one fresh identity for the product of the two positive
colours, and exclude even that identity from the height charge.
Both values of every actual cut are positive; the charge is
therefore seven times exactly |T|². -/
namespace P13.OneHole.ForestCut

open P11.FixedTyping P11.FixedTyping.BinaryCFG
open P13.OneHole.ForestGreen

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

def pairCompact : WithOne (T×T)→* PairValue T where
  toFun := WithOne.recOneCoe 1 (fun x => ((x.1 : WithOne T),(x.2 : WithOne T)))
  map_one' := rfl
  map_mul' x y := by
    induction x using WithOne.recOneCoe <;> induction y using WithOne.recOneCoe <;>
      simp [WithOne.recOneCoe,←WithOne.coe_mul]
    rfl

omit [Fintype T] in
theorem pairCompact_coe (x : T×T) : pairCompact (x : WithOne (T×T))=
    ((x.1 : WithOne T),(x.2 : WithOne T)) := rfl

omit [Fintype T] in
theorem pairCompact_injective : Function.Injective (pairCompact (T:=T)) := by
  intro x y h
  induction x using WithOne.recOneCoe <;> induction y using WithOne.recOneCoe
  · rfl
  · rename_i y
    have h' : (1 : WithOne T)=(y.1 : WithOne T) := congrArg Prod.fst h
    simp at h'
  · rename_i x
    have h' : (x.1 : WithOne T)=(1 : WithOne T) := congrArg Prod.fst h
    simp at h'
  · rename_i x y
    exact congrArg (fun a : T×T => (a : WithOne (T×T))) (Prod.ext
      (WithOne.coe_inj.mp (congrArg Prod.fst h)) (WithOne.coe_inj.mp (congrArg Prod.snd h)))

omit [Fintype T] in
private theorem positive_product_ne_one (a : T×T) (l r : WithOne (T×T)) :
    l*(a : WithOne (T×T))*r≠1 := by
  induction l using WithOne.recOneCoe <;> induction r using WithOne.recOneCoe <;>
    simp [←WithOne.coe_mul]

omit [Fintype T] in
theorem positive_J_closed (a : T×T) {b : WithOne (T×T)} (hJ : SameJ (a : WithOne (T×T)) b) :
    ∃ x : T×T,b=(x : WithOne (T×T)) := by
  induction b using WithOne.recOneCoe
  · obtain ⟨l,r,h⟩ := hJ.2
    exact (positive_product_ne_one a l r h.symm).elim
  · exact ⟨_,rfl⟩

omit [Semigroup T] [Fintype T] in
theorem OrderedTree.map_value {S U : Type*} [Semigroup S] [Semigroup U]
    (φ : S→ₙ* U) {v : ℕ→ℕ→S} {h i j : ℕ} (H : OrderedTree v h i j) :
    OrderedTree (fun a b => φ (v a b)) h i j := by
  induction h generalizing i j with
  | zero => exact H
  | succ h ih =>
    change j=i+1 ∨ ∃ _ _, _ at H ⊢
    rcases H with hh|⟨r,c,hr,hi,hj,hPart,hId⟩
    · exact .inl hh
    · refine .inr ⟨r,c,hr,hi,hj,fun k => ⟨(hPart k).1,ih (hPart k).2⟩,?_⟩
      intro hr'
      obtain ⟨a,ha,hc⟩ := hId hr'
      exact ⟨φ a,by rw [←map_mul,ha],fun k => congrArg φ (hc k)⟩

theorem finite_pair_forest_compact {n : ℕ} (u : ShorteningTape p n)
    (t : PosWord A→ₙ* T) (hn : 0 < n) :
    GoodTree (fun i j => u.walk t i (j-i)) (7*(Fintype.card T)^2) 0 n := by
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
  have H := finite_forest_allowed V K hK hn (fun i j _ => hMem i j) (fun i j k _ => hMul i j k)
  have H' : OrderedTree V (7*(Fintype.card T)^2) 0 n := by
    have hInc : (upperSet (V 0 n) ∩ K).card≤(Fintype.card T)^2 := by
      rw [←hCard]
      exact Finset.card_le_card Finset.inter_subset_right
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_left 7 hInc)
    rw [hd]
    exact H.raiseBy d
  exact tree_to_GoodTree (congr_inside (H'.map_value pairCompact.toMulHom) (fun i j _ hi hj => hWalk i j hi hj))

end P13.OneHole.ForestCut
