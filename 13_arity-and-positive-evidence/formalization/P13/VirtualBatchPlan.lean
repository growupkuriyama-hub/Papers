import P13.VirtualExchangeWitness
import P13.ShortestPowerSlot

/-! The prefix of each virtual site remains after shortening
only the gaps between the whole retained intervals. Each row
contains a genuine source change. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X : N} {p : Parse G X}

structure VirtualBatch (p : Parse G X) (a : PosWord A) (pre : List A) (d m : ℕ) (z : Word A) where
  start : ℕ
  stop : ℕ
  aligned : start≤stop
  code : BatchCode p a pre start stop d m z

namespace VirtualBatch
variable {a : PosWord A} {pre : List A} {d m : ℕ} {z : Word A}

def point (x : VirtualBatch p a pre d m z) : ℕ := x.start+x.code.front

theorem stop_eq (x : VirtualBatch p a pre d m z) : x.stop=x.point+m*d := by
  have h := x.code.span
  unfold point
  have hok := x.aligned
  omega

theorem front_in_width (x : VirtualBatch p a pre d m z) :
    x.code.front≤x.stop-x.start := by
  rw [x.code.span]
  exact Nat.le_add_right _ _

theorem virtual_plan_of_batches (xs : List (VirtualBatch p a pre d m z)) (n : ℕ)
    (hLen : xs.length=n+1) (hOrd : xs.Pairwise fun x y => x.stop≤y.start)
    (hFit : ∀ x∈xs, pre.length+x.stop*a.val.length≤p.yield.length)
    {T : ℕ} (short : ShortChoice G T) :
    ∃ P : VirtualDisplay p a.val z n,
      (∀ j : Fin (n+1), ∃ h : j.val<xs.length,
        P.left j.val=pre.length+(xs[j.val]'h).start*a.val.length ∧
        P.right j.val=pre.length+(xs[j.val]'h).stop*a.val.length ∧
        P.front j.val=(xs[j.val]'h).code.front) ∧
      ∀ j<n, (P.gap_word j).length≤(2*p.height+1)*T+P.front (j+1)*a.val.length := by
  classical
  have hNE : xs≠[] := by
    intro h
    rw [h,List.length_nil] at hLen
    omega
  let first := xs.head hNE
  let atSite (j : ℕ) : VirtualBatch p a pre d m z := if h : j<xs.length then xs[j]'h else first
  let left (j : ℕ) := pre.length+(atSite j).start*a.val.length
  let right (j : ℕ) := pre.length+(atSite j).stop*a.val.length
  let front (j : ℕ) := (atSite j).code.front
  have hAt (j : ℕ) (h : j≤n) : atSite j=xs[j]'(by omega) := dif_pos (by omega)
  have hOrder (j : ℕ) (hj : j<n) : right j≤left (j+1) := by
    dsimp only [right,left]
    rw [hAt j hj.le,hAt (j+1) (by omega)]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    exact List.pairwise_iff_getElem.mp hOrd _ _ (by omega) (by omega) (by omega)
  have hSite (j : ℕ) : left j≤right j :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (atSite j).aligned) _
  have hRF (j : ℕ) (hj : j≤n) : right j≤p.yield.length := by
    dsimp only [right]
    rw [hAt j hj]
    exact hFit _ (List.getElem_mem _)
  choose gap hg using (fun j (hj : j<n) => ParseChange.factor_short p short (hOrder j hj)
    ((hSite (j+1)).trans (hRF (j+1) (by omega))))
  let gapWord (j : ℕ) : Word A := if h : j<n then
    FreeMonoid.ofList (gap j h).factor*a.val^(front (j+1)) else 1
  refine ⟨⟨left,right,front,fun j _ => (atSite j).code.code,gap,
    fun j _ => (atSite j).code.shape,gapWord,fun j hj => dif_pos hj,fun j _ => hSite j,hOrder⟩,?_,?_⟩
  · intro j
    refine ⟨by have := j.isLt; omega,?_⟩
    change left j.val=_ ∧ right j.val=_ ∧ front j.val=_
    simp [left,right,front,hAt j.val (by have := j.isLt; omega)]
    exact congrArg (fun x => x.code.front) (hAt j.val (by have := j.isLt; omega))
  · intro j hj
    simp only [gapWord,dif_pos hj,FreeMonoid.length_mul,word_length_pow]
    exact Nat.add_le_add_right (hg j hj) _

end VirtualBatch
end P13.OneHole
