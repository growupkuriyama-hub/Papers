import P13.ShortChangeContext

/-! Concrete changes at padded sites and unchanged aligned factors.
These give the literal pieces used in the local-period descent. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N : Type*} {G : BinaryCFG N A} {X Y : N} {p : Parse G X}
variable {a : List A} {R base : ℕ}

theorem ParseChange.unchanged_factor (p : Parse G X) (l r : ℕ) :
    (ParseChange.unchanged p l r).factor=slice p.yield l (r-l) := by
  simp only [ParseChange.unchanged,ParseChange.factor,List.map_nil,renderEdits,List.drop_take,slice]

theorem slice_aligned_power (a : List A) (i k R : ℕ) (h : i+k≤R) :
    slice (powerWord a R) (i*a.length) (k*a.length)=powerWord a k := by
  have hR : R=i+(k+(R-i-k)) := by omega
  conv_lhs => rw [hR,powerWord_add a i,powerWord_add a k]
  unfold slice
  rw [←powerWord_length a i,List.drop_left,←powerWord_length a k,List.take_left]

theorem unchanged_aligned_power (p : Parse G X) (pre a post : List A) (R i k : ℕ)
    (hWord : p.yield=pre++powerWord a R++post) (h : i+k≤R) :
    (ParseChange.unchanged p (pre.length+i*a.length) (pre.length+(i+k)*a.length)).factor =
      powerWord a k := by
  rw [ParseChange.unchanged_factor,Nat.add_sub_add_left,Nat.add_mul,Nat.add_sub_cancel_left,hWord]
  rw [slice_middle pre (powerWord a R) post (by
    rw [powerWord_length,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ h)]
  exact slice_aligned_power a i k R h

namespace GuardedFrame
def changeAt (w : GuardedFrame p Y a R base) (alt : Parse G Y) :
    ParseChange p w.lo w.hi where
  edits := [BatchSite.location alt 0 w.frame.site]
  sorted := List.pairwise_singleton _ _
  inside := by
    intro v hv
    have he := List.mem_singleton.mp hv
    subst v
    exact ⟨(w.padding alt).left_le,(w.padding alt).right_le⟩
  actual := by
    intro v hv
    have he := List.mem_singleton.mp hv
    subst v
    exact ⟨w.frame.site.context,w.frame.site.original,by simp only [BatchSite.location,Nat.zero_add]⟩

theorem changeAt_factor (w : GuardedFrame p Y a R base) (alt : Parse G Y)
    {pre post : List A} (ha : 0 < a.length) (hbase : pre.length=base)
    (hWord : p.yield=pre++powerWord a R++post) :
    (w.changeAt alt).factor=paddedReplacement w.frame alt := by
  let e := w.padding alt
  have hr : e.raw.start≤w.hi := e.ordered.trans e.right_le
  have h := w.replacement_from_source alt ha hbase hWord
  change renderEdits (p.yield.take w.hi) (fun _ => true) [e.raw] w.lo 0=_
  simp only [renderEdits]
  have hCut : slice (p.yield.take w.hi) w.lo (e.raw.start-w.lo)=
      slice p.yield w.lo (e.raw.start-w.lo) := by
    unfold slice
    rw [List.drop_take,List.take_take,Nat.min_eq_left (Nat.sub_le_sub_right hr _)]
  rw [hCut,List.drop_take]
  exact h


/-- Keep a prescribed number of old copies immediately before
one changed site and shorten both remote exteriors. This is the
literal and context-cost part of condition (c) in the exchange
application. The cost is charged to the original subtree. -/
theorem short_context_before_guarded [Fintype N] {Z : N}
    (w : GuardedFrame p Y a R base) (alt : Parse G Y)
    (C : ParseContext G X Z) (hZ : Z∈G.initial) (short : ShortChoice G T)
    {pre post : List A} (ha : 0 < a.length) (hbase : pre.length=base)
    (hWord : p.yield=pre++powerWord a R++post)
    {i j : ℕ} (hAt : w.lo = pre.length + i * a.length) (hj : j ≤ i) (hi : i ≤ R) :
    ∃ l r : Word A, l.length+r.length≤2*((2*p.height+1)*T)+Fintype.card N*T ∧
      l*(FreeMonoid.ofList a^j * FreeMonoid.ofList (paddedReplacement w.frame alt))*r∈G.lang := by
  let start := pre.length+(i-j)*a.length
  have hStart : start≤w.lo := by
    rw [hAt]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  have hOrder : w.lo≤w.hi := by
    unfold GuardedFrame.lo GuardedFrame.hi FramedSite.lo FramedSite.hi
    omega
  have hEnd : w.hi≤p.yield.length := by
    have h := w.rightGuard
    rw [hWord,List.length_append,List.length_append,powerWord_length]
    unfold GuardedFrame.hi FramedSite.hi
    omega
  let before := ParseChange.unchanged p start w.lo
  let edit := before.append (w.changeAt alt) hStart hOrder
  have hF : before.factor=powerWord a j := by
    have hs := unchanged_aligned_power p pre a post R (i-j) j hWord (by omega)
    rw [Nat.sub_add_cancel hj,←hAt] at hs
    exact hs
  have hEdit : edit.factor=powerWord a j++paddedReplacement w.frame alt := by
    rw [show edit.factor=before.factor++(w.changeAt alt).factor from
      ParseChange.factor_append before (w.changeAt alt) hStart hOrder,hF,w.changeAt_factor alt ha hbase hWord]
  obtain ⟨l,r,hl,hMem⟩ := ParseChange.short_outer_context p C hZ short edit
    (hStart.trans hOrder) hEnd
  rw [hEdit,FreeMonoid.ofList_append,powerWord_ofList] at hMem
  exact ⟨l,r,hl,hMem⟩

end GuardedFrame
end P13.OneHole
