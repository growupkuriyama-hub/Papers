import P13.GuardedInnerWord
import P13.DescentBudget

/-! Aligned windows and the attainable short-change budget. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] {G : BinaryCFG N A} {X : N}

abbrev CopyChange (p : Parse G X) (base b K B cap : ℕ) :=
  {w : WindowChange p (base+K*b) (base+(K+B)*b) cap //
    (w.l-base)%b=0 ∧ (w.r-base)%b=0}

/-- Restrict the allowed window bounds or enlarge the budget without
changing the actual word or the fact that the cuts are aligned. -/
def CopyChange.weaken {p : Parse G X} {base b K L B D cap cap' : ℕ}
    (w : CopyChange p base b K B cap) (hL : L≤K) (hR : K+B≤L+D)
    (hCap : cap≤cap') : CopyChange p base b L D cap' :=
  ⟨⟨w.val.l,w.val.r,(Nat.add_le_add_left (Nat.mul_le_mul_right b hL) _).trans w.val.ge,
    w.val.lt,w.val.le.trans (Nat.add_le_add_left (Nat.mul_le_mul_right b hR) _),w.val.fit,
    w.val.change,w.val.short.trans hCap⟩,w.property⟩

theorem CopyChange.floor_of_super {p : Parse G X} {base b K B D cap d : ℕ}
    (s : PosWord A →ₙ* S) (h : B≤D)
    (hMin : ∀ v : CopyChange p base b K D cap, d≤v.val.imageRank s)
    (u : CopyChange p base b K B cap) : d≤u.val.imageRank s := by
  let v : CopyChange p base b K D cap :=
    CopyChange.weaken (p:=p) (base:=base) (b:=b) (K:=K) (L:=K)
      (B:=B) (D:=D) (cap:=cap) (cap':=cap) u le_rfl (Nat.add_le_add_left h K) le_rfl
  exact hMin v

/-- The displayed budget recurrence in the proof; in particular
its constants do not depend on the grammar or on R. -/
def nextGamma (b r γ : ℕ) := r*(γ+4*b+3)

theorem short_word_display_budget {b r γ P H k : ℕ} (hP : 0<P) (hH : H≤P)
    (hk : k≤γ*P+2*H+4*b) : r*(k+H)≤nextGamma b r γ*P := by
  unfold nextGamma
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hb : 4*b≤4*b*P := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4*b) hP
  rw [Nat.add_mul,Nat.add_mul]
  omega

end P13.OneHole
