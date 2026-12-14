import P13.ForestHeightBridge
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! Ordered-cut factorization. If an interval between equal cut
colours has the designated idempotent value, remove one colour at a
time. The equal-colour gaps are joined at one node and the two
outer pieces use at most two binary nodes. This is the inner
factorization-tree argument, independent of the Green relations. -/
namespace P13.OneHole.ForestCut

variable {V C : Type*} [Semigroup V] [DecidableEq C]

theorem OrderedTree.raise {w : ℕ→ℕ→V} {h i j : ℕ}
    (H : OrderedTree w h i j) : OrderedTree w (h+1) i j := by
  induction h generalizing i j with
  | zero => exact .inl H
  | succ h ih =>
    change j=i+1 ∨ ∃ _ _, _ at H ⊢
    rcases H with hx|⟨r,c,hR,hI,hJ,hC,hId⟩
    · exact .inl hx
    · exact .inr ⟨r,c,hR,hI,hJ,fun k => ⟨(hC k).1,ih (hC k).2⟩,hId⟩

theorem OrderedTree.leaf {w : ℕ→ℕ→V} {i j : ℕ} (h : ℕ) (he : j=i+1) :
    OrderedTree w h i j := by
  cases h with
  | zero => exact he
  | succ h => exact .inl he

theorem OrderedTree.binary {w : ℕ→ℕ→V} {h i j k : ℕ}
    (h₁ : i<j) (h₂ : j<k) (a : OrderedTree w h i j) (b : OrderedTree w h j k) :
    OrderedTree w (h+1) i k := by
  let cut : Fin (2+1)→ℕ := ![i,j,k]
  refine .inr ⟨2,cut,le_rfl,rfl,rfl,?_ ,fun h => (by omega : False).elim⟩
  intro v
  fin_cases v
  · exact ⟨h₁,a⟩
  · exact ⟨h₂,b⟩

variable (w : ℕ→ℕ→V) (lab : ℕ→C) (idem : C→V)

theorem forest_of_palette
    (hId : ∀ a,idem a*idem a=idem a)
    (hEq : ∀ i j,i<j → lab i=lab j → w i j=idem (lab i))
    (P : Finset C) {i j : ℕ} (hi : i<j)
    (hAll : ∀ c,i<c → c<j → lab c∈P) :
    OrderedTree w (3*P.card) i j := by
  classical
  induction P using Finset.strongInductionOn generalizing i j
  rename_i P ih
  by_cases hLeaf : j=i+1
  · exact OrderedTree.leaf _ hLeaf
  let a := lab (i+1)
  have ha : a∈P := hAll _ (by omega) (by omega)
  let B := (Finset.Ioo i j).filter (fun k => lab k=a)
  have bMem (k : ℕ) : k∈B ↔ i<k ∧ k<j ∧ lab k=a := by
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
  let H := 3*(P.erase a).card
  have hH : 3*P.card=H+3 := by
    dsimp [H]
    rw [Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr ⟨a,ha⟩
    omega
  have sub {u v : ℕ} (hu : i≤u) (hv : v≤j) (hlt : u<v)
      (hNo : ∀ z,u<z → z<v → z∉B) : OrderedTree w H u v := by
    apply ih _ (Finset.erase_ssubset ha) hlt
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
    exact ((OrderedTree.binary (bAt 0).1 (bAt 0).2.1 hL hR).raise).raise
  · have hMid : OrderedTree w (H+1) (c 0) (c (Fin.last r)) := by
      by_cases h1 : r=1
      · let k : Fin r := ⟨0,by omega⟩
        have h0' : k.castSucc=0 := rfl
        have h1' : k.succ=Fin.last r := Fin.ext h1.symm
        have hg := (hGap k).raise
        rwa [h0',h1'] at hg
      · refine .inr ⟨r,c,by omega,rfl,rfl,?_,?_⟩
        · exact fun k => ⟨hc (by change k.val<k.val+1; omega),hGap k⟩
        · intro _
          refine ⟨idem a,hId a,fun k => ?_⟩
          have h := hEq (c k.castSucc) (c k.succ) (hc (by change k.val<k.val+1; omega))
            ((bAt _).2.2.trans (bAt _).2.2.symm)
          rwa [(bAt _).2.2] at h
    have hMidPos : c 0<c (Fin.last r) := hc (by change 0<r; omega)
    have hFirst := OrderedTree.binary (bAt 0).1 hMidPos hL.raise hMid
    exact OrderedTree.binary ((bAt 0).1.trans hMidPos) (bAt _).2.1 hFirst hR.raise.raise

/-- Prefix products supply the cut colours for group-valued intervals.
No Green-relation or factorization existence premise is used. -/
theorem group_RamseyanHeight (G : Type*) [Group G] [Fintype G] : RamseyanHeight G := by
  classical
  intro n w hn hMul
  let label (i : ℕ) : G := if i=0 then 1 else w 0 i
  let w' (i j : ℕ) := if j≤n then w i j else (label i)⁻¹*label j
  have hh (i j : ℕ) (hi : i<j) (he : label i=label j) : w' i j=1 := by
    by_cases hj : j≤n
    · simp only [w',if_pos hj]
      by_cases h0 : i=0
      · subst i
        simpa [label,show j≠0 by omega] using he.symm
      · have hj' : j≠0 := by omega
        have H := hMul 0 i j (by omega) hi hj
        simp only [label,h0,hj',if_false] at he
        rw [←he] at H
        exact mul_left_cancel (H.symm.trans (mul_one _).symm)
    · simp [w',hj,he]
  have H := forest_of_palette w' label (fun _ => 1) (fun _ => one_mul _) hh Finset.univ
    (i:=0) (j:=n) hn (fun c _ _ => Finset.mem_univ (label c))
  -- The tree lies entirely within the encoded prefix.
  have transport {i j h : ℕ} (bound : j≤n) (tree : OrderedTree w' h i j) :
      OrderedTree w h i j := by
    induction h generalizing i j with
    | zero => exact tree
    | succ h ih =>
      change j=i+1 ∨ ∃ _ _, _ at tree ⊢
      rcases tree with hJ|⟨r,c,hr,hc0,hcR,hChildren,hId⟩
      · exact .inl hJ
      · have hm : StrictMono c := Fin.strictMono_iff_lt_succ.mpr (fun k => (hChildren k).1)
        have hc (k : Fin r) : c k.succ≤n :=
          (hm.monotone (Fin.le_last _)).trans (hcR ▸ bound)
        refine .inr ⟨r,c,hr,hc0,hcR,fun k => ⟨(hChildren k).1,ih (hc k) (hChildren k).2⟩,?_⟩
        intro hh
        obtain ⟨x,hx,hPart⟩ := hId hh
        exact ⟨x,hx,fun k => by simpa only [w',if_pos (hc k)] using hPart k⟩
  simpa only [Finset.card_univ] using transport le_rfl H

end P13.OneHole.ForestCut
