import P13.AlignedSiteChange
import P13.ExchangeComplete

/-! Two hypotheses of the exchange application in the larger
window. The remaining display hypothesis requires the actual
short changes in the intervening gaps. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} {G : BinaryCFG N A} [Semigroup S] {X Y Z : N} {p : Parse G X}

def GuardedFrame.copyPos {a : List A} {R base : ℕ} (g : GuardedFrame p Y a R base) : ℕ :=
  (g.lo-base)/a.length

theorem GuardedFrame.copyPos_eq {a : List A} {R base : ℕ} (g : GuardedFrame p Y a R base)
    (hbase : base≤g.lo) (halign : (g.lo-base)%a.length=0) :
    g.lo=base+g.copyPos*a.length := by
  have h := Nat.mod_add_div (g.lo-base) a.length
  rw [halign,Nat.zero_add] at h
  unfold GuardedFrame.copyPos
  rw [Nat.mul_comm, h]
  omega

theorem GuardedFrame.lo_lt_hi {a : List A} {R base : ℕ} (g : GuardedFrame p Y a R base)
    (ha : 0<a.length) : g.lo<g.hi := by
  unfold GuardedFrame.lo GuardedFrame.hi FramedSite.lo FramedSite.hi
  omega

/-- In the final U copies of a 3U-copy lot, the difference of
any two selected starts is at most U; the 2D copies before the
later site are inside the original lot. -/
theorem exchange_ac [Fintype N] (p : Parse G X) (C : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a) (pre post : List A)
    (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (K U : ℕ) (hFit : K+3*U≤R)
    (gs : List (GuardedFrame p Y a.val.toList R pre.length)) (alt : Parse G Y) {T : ℕ} (short : ShortChoice G T)
    (hSite : ∀ g∈gs, pre.length+(K+2*U)*a.val.length≤g.lo ∧
      g.hi≤pre.length+(K+3*U)*a.val.length ∧ (g.lo-pre.length)%a.val.length=0)
    (hOrdered : gs.Pairwise (fun u v => u.hi≤v.lo)) :
    let q : Fin gs.length → ℕ := fun i => gs[i.val].copyPos
    StrictMono q ∧ (∀ i j, q j-q i≤U) ∧
    (∀ j k, 0<j → j<k → k≤3*U → ∀ l r : Word A,
      ¬(l*a.val^j*r∈G.lang ∧ l*a.val^k*r∈G.lang)) ∧
    (∀ i j : Fin gs.length, i<j → ∃ l r : Word A,
      l.length+r.length≤2*((2*p.height+1)*T)+Fintype.card N*T ∧
      l*(a.val^(2*(q j-q i))*FreeMonoid.ofList (paddedReplacement gs[j.val].frame alt))*r∈G.lang) := by
  let q : Fin gs.length → ℕ := fun i => gs[i.val].copyPos
  have hb : 0<a.val.length := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  have hAt (i : Fin gs.length) : gs[i.val].lo=pre.length+q i*a.val.length := by
    have h := hSite _ (List.getElem_mem i.isLt)
    exact gs[i.val].copyPos_eq ((Nat.le_add_right _ _).trans h.1) h.2.2
  have hStrict : StrictMono q := by
    intro i j hij
    have h := List.pairwise_iff_getElem.mp hOrdered i.val j.val i.isLt j.isLt hij
    have hL : gs[i.val].lo<gs[j.val].lo := (gs[i.val].lo_lt_hi hb).trans_le h
    rw [hAt i,hAt j] at hL
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left hL)
  have hBounds (i : Fin gs.length) : K+2*U≤q i ∧ q i≤K+3*U := by
    obtain ⟨hLo,hHi,_⟩ := hSite _ (List.getElem_mem i.isLt)
    have hUp := (gs[i.val].lo_lt_hi hb).le.trans hHi
    rw [hAt i] at hLo hUp
    exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hLo) hb,
      Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hUp) hb⟩
  have hSpan (i j : Fin gs.length) : q j-q i≤U := by
    have hi := (hBounds i).1
    have hj := (hBounds j).2
    omega
  refine ⟨hStrict,hSpan,?_,?_⟩
  · intro j k hPos hLT hK
    exact distinct_powers_of_le_period s a hSub idem hR hPos hLT (hK.trans (by omega))
  · intro i j hij
    have hLo := (hBounds i).1
    have hHi := (hBounds j).2
    obtain ⟨l,r,hE,hAcc⟩ := gs[j.val].short_context_before_guarded alt C hZ short hb rfl hWord
      (hAt j) (show 2*(q j-q i)≤q j by omega) (hHi.trans hFit)
    exact ⟨l,r,hE,by simpa only [FreeMonoid.ofList_toList] using hAcc⟩

end P13.OneHole
