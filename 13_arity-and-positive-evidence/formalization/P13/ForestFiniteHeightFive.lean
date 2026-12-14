import P13.ForestJRows
import P13.ForestJPaletteFour

/-! An unconditional, conservative linear height estimate from the
verified J-decomposition. This bound does not replace the sharper
factor 3 cited in Paper 13. -/
namespace P13.OneHole.ForestGreen

open P13.OneHole.ForestCut
variable {M : Type*} [Monoid M] [Fintype M]

omit [Fintype M] in
private theorem weaken_five {w : ℕ→ℕ→M} {h h' i j : ℕ}
    (T : OrderedTree w h i j) (hH : h≤h') : OrderedTree w h' i j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hH
  exact T.raiseBy k

private theorem singleton_J_forest (w : ℕ→ℕ→M) (a : M) (m : ℕ) (hm : 0 < m)
    (hJ : ∀ i j,i < j → j≤m → SameJ (w i j) a)
    (hMul : ∀ i j k,i < j → j < k → k≤m → w i k=w i j*w j k)
    (hThin : (jClass a).card=1) : OrderedTree w 1 0 m := by
  classical
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hThin
  have hValue (i j : ℕ) (hi : i < j) (hj : j≤m) : w i j=e := by
    have hx := mem_jClass.mpr (hJ i j hi hj).symm
    rwa [he,Finset.mem_singleton] at hx
  by_cases h1 : m=1
  · exact OrderedTree.leaf _ h1
  refine .inr ⟨m,Fin.val,by omega,rfl,rfl,fun k => ⟨by change k.val < k.val+1; omega,rfl⟩,?_⟩
  intro h
  have he' := hMul 0 1 2 (by decide) (by decide) (by omega)
  rw [hValue 0 2 (by decide) (by omega),hValue 0 1 (by decide) (by omega),
    hValue 1 2 (by decide) (by omega)] at he'
  exact ⟨e,he'.symm,fun k => hValue k.castSucc.val k.succ.val (by change k.val < k.val+1; omega)
    (by have := k.isLt; change k.val+1≤m; omega)⟩

theorem finite_forest_allowed_five [DecidableEq M] (w : ℕ→ℕ→M) (K : Finset M)
    (hK : ∀ x y,x∈K → SameJ x y → y∈K) {L R : ℕ} (hLR : L < R)
    (hValues : ∀ i j,L ≤ i → i < j → j ≤ R → w i j∈K)
    (hMul : ∀ i j k,L ≤ i → i < j → j < k → k ≤ R → w i k=w i j*w j k) :
    OrderedTree w (5*(upperSet (w L R) ∩ K).card) L R := by
  classical
  generalize hC : (upperSet (w L R) ∩ K).card=N
  induction N using Nat.strong_induction_on generalizing L R with
  | h N ih =>
    let a := w L R
    let base := 5*(strictlyUpperSet a ∩ K).card
    let J := (jClass a).card
    have Jpos : 0<J := Finset.card_pos.mpr ⟨a,mem_jClass.mpr ⟨leJ_refl _,leJ_refl _⟩⟩
    have ha : a∈K := hValues L R le_rfl hLR le_rfl
    have hJin : jClass a ⊆ K := fun z hz => hK a z ha (mem_jClass.mp hz)
    have hnPartition : (strictlyUpperSet a ∩ K) ∪ jClass a=upperSet a ∩ K := by
      rw [←Finset.inter_eq_left.mpr hJin,←Finset.union_inter_distrib_right,(upper_partition a).2]
    have hnDisjoint : Disjoint (strictlyUpperSet a ∩ K) (jClass a) :=
      (upper_partition a).1.mono_left (Finset.inter_subset_left)
    have cardPartition : (strictlyUpperSet a ∩ K).card+(jClass a).card=(upperSet a ∩ K).card := by
      rw [←Finset.card_union_of_disjoint hnDisjoint,hnPartition]
    have hSum : base+5*J=5*N := by
      dsimp [base,J]
      rw [←Nat.mul_add,cardPartition,hC]
    have higher {i j : ℕ} (hi : L ≤ i) (hij : i < j) (hj : j ≤ R)
        (hs : StrictAbove a (w i j)) : OrderedTree w base i j := by
      have hB : (upperSet (w i j) ∩ K).card≤(strictlyUpperSet a ∩ K).card :=
        Finset.card_le_card (Finset.inter_subset_inter (higher_upper_subset hs) (Finset.Subset.refl K))
      have hS : (upperSet (w i j) ∩ K).card<N := by
        have he := cardPartition
        change (upperSet a ∩ K).card=N at hC
        rw [hC] at he
        dsimp [J] at Jpos
        omega
      have T := ih _ hS hij (fun l r hl hr hEnd => hValues l r (hi.trans hl) hr (hEnd.trans hj))
        (fun l m r hl h₁ h₂ hr => hMul l m r (hi.trans hl) h₁ h₂ (hr.trans hj)) rfl
      exact weaken_five T (Nat.mul_le_mul_left _ hB)
    obtain ⟨m,⟨B⟩⟩ := rows_from_suffixes (decompose_from_root w hLR hMul)
    have hm : 0 < m := by
      by_contra h0
      have em : m=0 := by omega
      have hel : (Fin.last m : Fin (m+1))=0 := Fin.ext em
      have he : B.cut 0=R := hel ▸ B.stop
      have hm := B.lead (he.symm ▸ hLR)
      rw [he] at hm
      exact hm.2 (leJ_refl a)
    let cut (i : ℕ) := if h : i≤m then B.cut ⟨i,by omega⟩ else B.cut (Fin.last m)
    have cutAt (i : ℕ) (hi : i≤m) : cut i=B.cut ⟨i,by omega⟩ := by simp [cut,hi]
    have cutMono {i j : ℕ} (hi : i≤j) (hj : j≤m) : cut i≤cut j := by
      rw [cutAt i (hi.trans hj),cutAt j hj]
      exact B.ordered.monotone hi
    have cutLt (i j : ℕ) (hi : i < j) (hj : j≤m) : cut i<cut j := by
      rw [cutAt i (hi.le.trans hj),cutAt j hj]
      exact B.ordered hi
    have hc0 : cut 0=B.cut 0 := cutAt 0 (Nat.zero_le _)
    have hcm : cut m=R := (cutAt m le_rfl).trans B.stop
    have cutLo {i : ℕ} (hi : i≤m) : L≤cut i := by
      have h := cutMono (Nat.zero_le i) hi
      rw [hc0] at h
      exact B.start.trans h
    have cutHi {i : ℕ} (hi : i≤m) : cut i≤R :=
      (cutMono hi le_rfl).trans hcm.le
    have atomJ (i : ℕ) (hi : i < m) : SameJ (w (cut i) (cut (i+1))) a := by
      rw [cutAt i hi.le,cutAt (i+1) (by omega)]
      exact B.block ⟨i,hi⟩
    have atomTree (i : ℕ) (hi : i < m) :
        OrderedTree w (base+1) (cut i) (cut (i+1)) := by
      have hPos := cutLt i (i+1) (by omega) (by omega)
      by_cases h1 : cut (i+1)=cut i+1
      · exact OrderedTree.leaf _ h1
      have ht : StrictAbove a (w (cut i+1) (cut (i+1))) := by
        have hh : cut i+1<cut (i+1) := by omega
        rw [cutAt i hi.le,cutAt (i+1) (by omega)] at hh ⊢
        exact B.tailAbove ⟨i,hi⟩ hh
      have htPos : cut i+1<cut (i+1) := by omega
      exact OrderedTree.binary (by omega) htPos (OrderedTree.leaf base rfl)
        (higher ((cutLo hi.le).trans (Nat.le_succ _)) htPos (cutHi (by omega)) ht)
    let Q (i j : ℕ) := w (cut i) (cut j)
    have hJ (i j : ℕ) (hij : i < j) (hj : j≤m) : SameJ (Q i j) a := by
      have ha := atomJ i (hij.trans_le hj)
      exact ⟨green_trans (subinterval_leJ w L R hMul (cutLo (hij.le.trans hj)) le_rfl
        (cutLt i (i+1) (by omega) (by omega)) (cutMono (by omega) hj) (cutHi hj)) ha.1,
        subinterval_leJ w L R hMul le_rfl (cutLo (hij.le.trans hj)) (cutLt i j hij hj) (cutHi hj) le_rfl⟩
    have hMulQ (i j k : ℕ) (hi : i < j) (hj : j < k) (hk : k≤m) : Q i k=Q i j*Q j k :=
      hMul _ _ _ (cutLo (hi.le.trans (hj.le.trans hk))) (cutLt i j hi (hj.le.trans hk))
        (cutLt j k hj hk) (cutHi hk)
    let charge := if J=1 then 1 else 4*J
    have hCharge : charge+2≤5*J := by
      by_cases hh : J=1 <;> simp only [charge,hh,if_true,if_false] <;> omega
    have qTree : OrderedTree Q charge 0 m := by
      by_cases hh : J=1
      · simp only [charge,hh,if_true]
        exact singleton_J_forest Q a m hm hJ hMulQ hh
      · simp only [charge,hh,if_false]
        exact oneJ_forest_four Q m a hm hJ hMulQ
    have tree := graft_tree w cut m (base+1) cutLt atomTree le_rfl qTree
    rw [hc0,hcm] at tree
    by_cases hb : L=B.cut 0
    · rw [←hb] at tree
      exact weaken_five tree (by omega)
    · have hPrefix : L<B.cut 0 := lt_of_le_of_ne B.start hb
      have hRight : B.cut 0<R := by
        have h := cutLt 0 m hm le_rfl
        rwa [hc0,hcm] at h
      have hA := higher (i:=L) (j:=B.cut 0) le_rfl hPrefix hRight.le (B.lead hPrefix)
      have hJoined := OrderedTree.binary hPrefix hRight (hA.raiseBy (1+charge))
        (by simpa only [Nat.add_assoc] using tree)
      exact weaken_five hJoined (by omega)

theorem finite_forest_upset_five (w : ℕ→ℕ→M) {L R : ℕ} (hLR : L < R)
    (hMul : ∀ i j k,L ≤ i → i < j → j < k → k ≤ R → w i k=w i j*w j k) :
    OrderedTree w (5*(upperSet (w L R)).card) L R := by
  classical
  simpa only [Finset.inter_univ] using
    finite_forest_allowed_five w Finset.univ (fun _ _ _ _ => Finset.mem_univ _) hLR
      (fun _ _ _ _ _ => Finset.mem_univ _) hMul

theorem finite_monoid_forest_five (w : ℕ→ℕ→M) (n : ℕ) (hn : 0 < n)
    (hMul : ∀ i j k,i < j → j < k → k ≤ n → w i k=w i j*w j k) :
    OrderedTree w (5*Fintype.card M) 0 n :=
  weaken_five (finite_forest_upset_five w hn (fun i j k _ => hMul i j k))
    (Nat.mul_le_mul_left _ (Finset.card_le_univ _))

end P13.OneHole.ForestGreen
