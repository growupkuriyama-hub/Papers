import P13.SiteLotSelection
import P13.SiteRounding

/-! Place the equal-phase buffered group inside the final copy lot,
with two copies reserved before taking the original branch count. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} {G : BinaryCFG N A} [Semigroup S]

/-- The offsets delimit the padded site in copy-relative
coordinates. The underlying parse occurrence is unchanged. -/
def WideFork.lotLo {X : N} {p : Parse G X} {J : ℕ} (base b : ℕ) (w : WideFork p J) : ℕ :=
  siteLo b (w.start-base)

def WideFork.lotHi {X : N} {p : Parse G X} {J : ℕ} (base b : ℕ) (w : WideFork p J) : ℕ :=
  siteHi b (w.stop-base)

/-- The geometric and quantitative portion of Lemma 5.5, before
running the simultaneous-replacement operation. The product
inequality is stronger than the displayed fractional bound. -/
theorem select_padded_sites [Fintype N] [DecidableEq N]
    {X : N} (p : Parse G X) {W : N} (outer : ParseContext G X W) (hW : W∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {R : ℕ} (hR : (R : WithTop ℕ)≤period G.lang a)
    (pre post : List A) (hWord : p.yield=pre++powerWord a.val.toList R++post)
    {T : ℕ} (short : ShortChoice G T) (K U B : ℕ)
    (hFit : K+U≤R) (hU : 5≤U) (hB : 2≤B) :
    let b := a.val.length
    ∃ ys : List (WideFork p (b*(B+2))),
      (∀ w∈ys, K*b≤w.lotLo pre.length b ∧ w.lotLo pre.length b < w.start-pre.length ∧
        w.stop-pre.length < w.lotHi pre.length b ∧ w.lotHi pre.length b≤(K+U)*b ∧
        w.lotLo pre.length b % b = 0 ∧ w.lotHi pre.length b % b = 0 ∧
        pre.length≤w.start ∧ 2*b≤w.start-pre.length ∧
        w.stop-pre.length+2*b≤R*b) ∧
      (∀ u∈ys, ∀ v∈ys, u.label=v.label ∧ u.width=v.width ∧
        (u.start-pre.length)%b=(v.start-pre.length)%b ∧
        u.lotHi pre.length b-u.lotLo pre.length b=v.lotHi pre.length b-v.lotLo pre.length b) ∧
      ys.Pairwise (fun u v => u.lotHi pre.length b≤v.lotLo pre.length b) ∧
      U-4 < (2*Fintype.card N*b^2*ys.length+2*p.height+1)*(B+2) := by
  let b := a.val.length
  let l := pre.length+(K+2)*b
  let r := pre.length+(K+U-2)*b
  let J := b*(B+2)
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  have hJ : 1<J := by
    have hOne : 1<4*b := by omega
    have hFour : 4*b≤J := by
      rw [Nat.mul_comm 4]
      exact Nat.mul_le_mul_left b (by omega)
    exact hOne.trans_le hFour
  have hStart : pre.length≤l := Nat.le_add_right _ _
  have hEnd : r≤pre.length+R*b := by
    unfold r
    exact Nat.add_le_add_left (Nat.mul_le_mul_right b (by omega)) _
  have hOrd : l<r := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) hb) _
  have hLen : r-l=(U-4)*b := by
    unfold r l
    rw [Nat.add_sub_add_left,←Nat.sub_mul]
    congr 1
    omega
  obtain ⟨ys,hInside,hEq,hPairs,hC⟩ := buffered_site_group p outer hW a s hSub idem hR pre post hWord
    l r J T short hJ hStart hEnd hOrd
  have hMargin (w : WideFork p J) (hw : w∈ys) :
      K*b+2*b≤w.start-pre.length ∧ w.stop-pre.length+2*b≤(K+U)*b := by
    obtain ⟨hl,hr⟩ := hInside w hw
    unfold l at hl
    rw [Nat.add_mul] at hl
    have hAdd : (K+U-2)*b+2*b=(K+U)*b := by rw [←Nat.add_mul,show K+U-2+2=K+U by omega]
    unfold r at hr
    omega
  have hh (w : WideFork p J) (hw : w∈ys) : 2*b≤w.start-pre.length := by have := (hMargin w hw).1; omega
  refine ⟨ys,?_,?_,?_,?_⟩
  · intro w hw
    have hM := hMargin w hw
    obtain ⟨h1,h2,h3,h4⟩ := site_inside_padded_window hb
      (Nat.sub_le_sub_right (Nat.le_add_right _ _) _) hM.1 hM.2
    exact ⟨h1,h2,h3,h4,siteLo_aligned hb,siteHi_aligned hb,hStart.trans (hInside w hw).1,
      hh w hw,hM.2.trans (Nat.mul_le_mul_right _ hFit)⟩
  · intro u hu v hv
    obtain ⟨hl,hw,hs,_⟩ := hEq u hu v hv
    refine ⟨hl,hw,hs,?_⟩
    have hu' : u.stop-pre.length=(u.start-pre.length)+u.width := by
      have hm := (hInside u hu).1
      dsimp only [WideFork.stop]
      omega
    have hv' : v.stop-pre.length=(v.start-pre.length)+v.width := by
      have hm := (hInside v hv).1
      dsimp only [WideFork.stop]
      omega
    unfold WideFork.lotHi WideFork.lotLo
    rw [hu',hv',hw]
    exact site_same_width hb (hh u hu) (hh v hv) hs
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hP := List.pairwise_iff_getElem.mp hPairs i j hi hj hij
    have hU' := (hInside _ (List.getElem_mem hi)).1
    have hV' := (hInside _ (List.getElem_mem hj)).1
    apply sites_disjoint_of_buffer hb
    have hFour : 4*b≤J := by
      rw [Nat.mul_comm 4]
      exact Nat.mul_le_mul_left b (by omega)
    have hL : pre.length≤ys[i].stop := hStart.trans (hU'.trans (Nat.le_add_right _ _))
    omega
  · rw [hLen] at hC
    have h' : (U-4)*b < ((2*Fintype.card N*b^2*ys.length+2*p.height+1)*(B+2))*b := by
      simpa only [J,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hC
    exact Nat.lt_of_mul_lt_mul_right h'

end P13.OneHole
