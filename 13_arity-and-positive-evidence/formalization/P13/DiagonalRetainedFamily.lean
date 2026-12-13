import P13.DiagonalBatchRank
import P13.DiagonalBatchSelection

/-! A single family of retained disjoint virtual sites sharing the
same positive word in the minimum ideal. The coordinates originate
in actual source frames and carry their full batch-width budget. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S] [Fintype S] {G : BinaryCFG N A}
variable {X Z : N} {p : Parse G X}

structure RetainedFamily (p : Parse G X) (a z : PosWord A) (pre : List A)
    (U n d m W : ℕ) where
  batch : Fin n → VirtualBatch p a pre d m z.val
  disjoint : ∀ i j, i<j → (batch i).stop≤(batch j).start
  lo : ∀ i, 2*U≤(batch i).start
  hi : ∀ i, (batch i).stop≤3*U
  width : ∀ i, (batch i).stop-(batch i).start≤W

namespace RetainedFamily
variable {a z : PosWord A} {pre : List A} {U n d m W : ℕ}
variable (g : RetainedFamily p a z pre U n d m W)

def point (i : Fin n) : ℕ := (g.batch i).point

theorem point_range (i : Fin n) : 2*U≤g.point i ∧ g.point i≤3*U := by
  have h1 := g.lo i
  have h2 := g.hi i
  have h3 := (g.batch i).stop_eq
  change 2*U≤(g.batch i).point ∧ (g.batch i).point≤3*U
  unfold VirtualBatch.point at *
  omega

theorem point_strict (hd : 0<d) (hm : 0<m) : StrictMono g.point := by
  intro i j hij
  have h1 := g.disjoint i j hij
  have h2 := (g.batch i).stop_eq
  have h3 := Nat.mul_pos hm hd
  change (g.batch i).point<(g.batch j).point
  have h4 : (g.batch j).start≤(g.batch j).point := Nat.le_add_right _ _
  omega
end RetainedFamily

namespace DiagonalSites
variable {a : PosWord A} {pre post : List A} {R U : ℕ} (g : DiagonalSites p a pre R U)

theorem atPos_range (i : ℕ) (h : i<g.frames.length) :
    2*U≤g.atPos i ∧ g.atPos i≤2*U+U := by
  unfold atPos
  rw [dif_pos h]
  have hh := g.hFit ⟨i,h⟩
  exact ⟨hh.1,by omega⟩

theorem retained_family (K : MinimalIdeal S) (s : PosWord A →ₙ* S)
    (onto : Function.Surjective s) (hF : FibreCondition K s) (hSub : SubOne G.lang s)
    (best : p.typedShortest (extendTyping s)) (idem : s a*s a=s a)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hUR : 3*U≤R) (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    {T : ℕ} (short : ShortChoice G T) (many : (Fintype.card S).factorial+2≤g.frames.length) :
    let m := (Fintype.card S).factorial
    let k := g.frames.length/(m+2)
    ∃ (d n : ℕ) (z : PosWord A), 0<d ∧ s z∈K.carrier ∧ s a*s z=s z ∧
      z.val.length<m*d*a.val.length ∧ k≤2*n ∧ g.frames.length≤(m+2)*(2*n+1) ∧
      Nonempty (RetainedFamily p a z pre U n d m (2*(U/k+1))) := by
  classical
  let m := (Fintype.card S).factorial
  let k := g.frames.length/(m+2)
  have hm : 0<m := Nat.factorial_pos _
  obtain ⟨d,hd,_,hGet,hMin⟩ := g.least_gap (by omega)
  have hRange := g.atPos_range
  have hGap (i : ℕ) (hi : i+1<g.frames.length) := g.atPos_spacing hi hMin
  obtain ⟨z,hz,hLen,hAbs,hRank⟩ := g.actual_batch_rank K s onto hF hSub best idem hWord
    hUR outer hZ short hd hMin hGet many
  obtain ⟨xs,hxs,hHalf,hCount,hShort⟩ :=
    retain_bounded_batches g.atPos hm hGap hRange many
  have hIx (i : Fin xs.length) : xs[i.val]<k := List.mem_range.mp (hxs.subset (List.getElem_mem _))
  have hEach (i : Fin xs.length) :
      ∃ v : VirtualBatch p a pre d m z.val,
        v.start=batchLo g.atPos m d xs[i.val] ∧ v.stop=batchHi g.atPos m d xs[i.val] := by
    rw [hz]
    obtain ⟨v,hS,hE,_⟩ := g.actual_batch s hSub idem hWord hUR outer hZ short hd hm hMin hGet (hIx i)
    exact ⟨v,hS,hE⟩
  choose batch hStart hEnd using hEach
  refine ⟨d,xs.length,z,g.hWidth.trans_le hd,hRank,hAbs,hLen,hHalf,hCount,⟨⟨batch,?_,?_,?_,?_⟩⟩⟩
  · intro i j hij
    have hOrd := List.pairwise_iff_getElem.mp ((List.pairwise_lt_range (n:=k)).sublist hxs)
      i.val j.val i.isLt j.isLt hij
    rw [hEnd i,hStart j]
    exact full_batch_disjoint g.atPos hm hGap hOrd (hIx j)
  · intro i
    rw [hStart i]
    obtain ⟨hl,_,_,_,_⟩ := full_batch_positions g.atPos hm hGap (hIx i)
    have hK := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt (hIx i))
    have hD : k*(m+2)≤g.frames.length := Nat.div_mul_le_self g.frames.length (m+2)
    change (xs[i.val]+1)*(m+2)≤k*(m+2) at hK
    rw [Nat.add_mul,Nat.one_mul] at hK
    have hI : xs[i.val]*(m+2)<g.frames.length := by omega
    exact (hRange _ hI).1.trans hl
  · intro i
    rw [hEnd i]
    obtain ⟨_,hr,_,_,_⟩ := full_batch_positions g.atPos hm hGap (hIx i)
    have hK := Nat.mul_le_mul_right (m+2) (Nat.succ_le_of_lt (hIx i))
    have hD : k*(m+2)≤g.frames.length := Nat.div_mul_le_self g.frames.length (m+2)
    change (xs[i.val]+1)*(m+2)≤k*(m+2) at hK
    rw [Nat.add_mul,Nat.one_mul] at hK
    have hI : xs[i.val]*(m+2)+m+1<g.frames.length := by omega
    exact hr.trans (by have h := (hRange _ hI).2; omega)
  · intro i
    rw [hEnd i,hStart i]
    exact hShort _ (List.getElem_mem _)

end DiagonalSites
end P13.OneHole
