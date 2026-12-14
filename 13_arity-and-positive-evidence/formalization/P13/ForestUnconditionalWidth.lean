import P13.ForestFiniteHeight
import P13.ShortWidthForestCut

/-! An unconditional explicit forest-based width estimate.
This estimate improves on using an arbitrary Ramsey bound but
does not assert the exact optional numerical line in the paper. -/
namespace P13.OneHole.ForestCut

open P11.FixedTyping P11.FixedTyping.BinaryCFG P13.Observation
open P13.OneHole.ForestGreen

variable {A N T : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}
variable [Semigroup T] [Fintype T]

omit [Fintype T] in
theorem tree_to_GoodTree {v : ℕ→ℕ→PairValue T} {h i j : ℕ} (H : OrderedTree v h i j) :
    GoodTree v h i j := by
  induction h generalizing i j with
  | zero => exact H
  | succ h ih =>
    change j=i+1 ∨ ∃ _ _, _ at H ⊢
    rcases H with hLeaf|⟨r,c,hr,hi,hj,hChildren,hId⟩
    · exact .inl hLeaf
    · exact .inr ⟨r,c,hr,hi,hj,fun k => ⟨(hChildren k).1,ih (hChildren k).2⟩,hId⟩

theorem finite_pair_forest {n : ℕ} (u : ShorteningTape p n) (t : PosWord A→ₙ* T) (hn : 0 < n) :
    GoodTree (fun i j => u.walk t i (j-i)) (7*(Fintype.card T+1)^2) 0 n := by
  letI : Fintype (WithOne T) := inferInstanceAs (Fintype (Option T))
  have hCard : Fintype.card (PairValue T)=(Fintype.card T+1)^2 := by
    rw [Fintype.card_prod,pow_two]
    change Fintype.card (Option T)*Fintype.card (Option T)=_
    rw [Fintype.card_option]
  have H := finite_monoid_forest_seven (fun i j => u.walk t i (j-i)) n hn
    (fun i j k hi hj _ => u.walk_splits t hi.le hj.le)
  rw [hCard] at H
  exact tree_to_GoodTree H

theorem safe_width_by_verified_forest (t : PosWord A→ₙ* T) (C : Tests T) (P : Set T) (hP : P∈C)
    {L R : ℕ} (hFit : R≤p.yield.length)
    (hOld : extendTyping t (FreeMonoid.ofList (ParseChange.unchanged p L R).factor)
      ∈ (fun z : T => (z : WithOne T)) '' P)
    (hMinimal : ∀ d : ParseChange p L R,
      extendTyping t (FreeMonoid.ofList d.factor) ∈ (fun z : T => (z : WithOne T)) '' P →
      R-L≤d.factor.length)
    (ds : List (DesignatedFactor p))
    (hOrder : ds.Pairwise (fun a b => a.hi≤b.lo))
    (hSpan : ∀ b∈ds, L≤b.lo ∧ b.hi≤R)
    (hSafe : ∀ b∈ds, ∃ e∈safeIdeal C, (b.block.colours t).1=(e : WithOne T)) :
    ds.length≤(2*(Fintype.card T).factorial)^(7*(Fintype.card T+1)^2) := by
  by_contra h
  have hn : ds≠[] := fun he => h (by simp [he])
  obtain ⟨u,hBounds,hStates⟩ := tape_of_designated t C ds hn hOrder hSpan hFit hSafe
  have hLen : 0 < ds.length := List.length_pos_of_ne_nil hn
  obtain ⟨v⟩ := safe_chain_from_tree u t C hStates _ (finite_pair_forest u t hLen) (Nat.lt_of_not_ge h)
  obtain ⟨d,hD,hPass⟩ := u.shortening_in_slot t C P hP v
    (hBounds v.i (v.lt.le.trans v.fit)).1 (hBounds v.j v.fit).2 hFit hOld
  exact (Nat.not_le_of_gt hD) (hMinimal d hPass)

end P13.OneHole.ForestCut
