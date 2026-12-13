import P13.SiteComplete
import P13.DiagonalSiteShortness

/-! The source sites for the current diagonal proof are the
actual sites of Lemma 5.5. Their copy positions and common
positive replacement are computed from the same parse. -/
namespace P13.OneHole
open P11.FixedTyping P11.FixedTyping.BinaryCFG P11.FixedTyping.LocalPeriod

variable {A N S : Type*} [Semigroup S]
variable {G : BinaryCFG N A} {X Y Z : N} {p : Parse G X}

theorem GuardedFrame.hi_eq_mul {a : List A} {R base : ℕ}
    (w : GuardedFrame p Y a R base) (hbase : base≤w.hi) (halign : (w.hi-base)%a.length=0) :
    w.hi=base+((w.hi-base)/a.length)*a.length := by
  have hh := Nat.mod_add_div (w.hi-base) a.length
  rw [halign,Nat.zero_add,Nat.mul_comm] at hh
  omega

structure DiagonalSites (p : Parse G X) (a : PosWord A) (pre : List A) (R U : ℕ) where
  label : N
  frames : List (GuardedFrame p label a.val.toList R pre.length)
  alt : Parse G label
  z : PosWord A
  width : ℕ
  q : Fin frames.length→ℕ
  hWidth : 0<width
  hShort : z.val.length<width*a.val.length
  hStrict : StrictMono q
  hSep : ∀ i j : Fin frames.length, i<j → q i+width≤q j
  hFit : ∀ i : Fin frames.length, 2*U≤q i ∧ q i+width≤3*U
  hLeft : ∀ i : Fin frames.length, frames[i.val].lo=pre.length+q i*a.val.length
  hRight : ∀ i : Fin frames.length, frames[i.val].hi=pre.length+(q i+width)*a.val.length
  hWord : ∀ i : Fin frames.length, paddedReplacement frames[i.val].frame alt=z.val.toList

theorem diagonal_source_sites [Fintype N] [DecidableEq N] (p : Parse G X) (outer : ParseContext G X Z) (hZ : Z∈G.initial)
    (a : PosWord A) (s : PosWord A →ₙ* S) (hSub : SubOne G.lang s) (idem : s a*s a=s a)
    {pre post : List A} {R U T : ℕ} (hWord : p.yield=pre++powerWord a.val.toList R++post)
    (hR : (R : WithTop ℕ)≤period G.lang a) (hU : 5≤U) (hUR : 3*U≤R)
    (short : ShortChoice G T) (hT : 0<T) :
    let b := a.val.length
    (U-4<(2*p.height+1)*(2*T+2)) ∨
    ∃ group : DiagonalSites p a pre R U,
      U-4<(2*Fintype.card N*b^2*group.frames.length+2*p.height+1)*(2*T+2) := by
  classical
  let b := a.val.length
  have hb : 0<b := Nat.pos_of_ne_zero (FreeMonoid.length_eq_zero.not.mpr a.property)
  obtain ⟨W,gs,hWin,hEqual,hOrd,hCount,hAlt⟩ :=
    select_guarded_frames p outer hZ a s hSub idem hR pre post hWord short (2*U) U (2*T)
      (by omega) hU (by omega)
  by_cases hNE : gs=[]
  · left
    simpa only [hNE,List.length_nil,Nat.mul_zero,Nat.zero_add] using hCount
  right
  obtain ⟨g₀,hg₀⟩ := List.exists_mem_of_ne_nil gs hNE
  let alt := (short g₀.frame.site.before).val
  have hAlt' : alt.yield.length≤T := (short g₀.frame.site.before).property
  let zz := paddedReplacement g₀.frame alt
  have hzz : zz≠[] := by
    intro he
    have hLen := congrArg List.length he
    simp only [zz,paddedReplacement,List.length_append,List.length_nil] at hLen
    change b+_+b=0 at hLen
    omega
  let z : PosWord A := ⟨FreeMonoid.ofList zz,fun he => hzz (congrArg FreeMonoid.toList he)⟩
  let q : Fin gs.length→ℕ := fun i => gs[i.val].copyPos
  let r : Fin gs.length→ℕ := fun i => (gs[i.val].hi-pre.length)/b
  have hL (i : Fin gs.length) : gs[i.val].lo=pre.length+q i*b := by
    obtain ⟨hLo,_,hMod,_,_⟩ := hWin _ (List.getElem_mem i.isLt)
    exact gs[i.val].copyPos_eq ((Nat.le_add_right _ _).trans hLo) hMod
  have hR' (i : Fin gs.length) : gs[i.val].hi=pre.length+r i*b := by
    obtain ⟨hLo,_,_,hMod,_⟩ := hWin _ (List.getElem_mem i.isLt)
    have hLo' := (Nat.le_add_right pre.length ((2*U)*b)).trans hLo
    exact gs[i.val].hi_eq_mul (hLo'.trans (gs[i.val].lo_lt_hi hb).le) hMod
  have hPos (i : Fin gs.length) : q i<r i := by
    have h := gs[i.val].lo_lt_hi hb
    rw [hL,hR'] at h
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left h)
  obtain ⟨j,hj,hjEq⟩ := List.getElem_of_mem hg₀
  let j₀ : Fin gs.length := ⟨j,hj⟩
  let w := r j₀-q j₀
  have hw : 0<w := Nat.sub_pos_of_lt (hPos j₀)
  have hwAll (i : Fin gs.length) : r i=q i+w := by
    have he := (hEqual gs[i.val] (List.getElem_mem i.isLt) gs[j₀.val] (List.getElem_mem j₀.isLt)).1
    rw [hL i,hL j₀,hR' i,hR' j₀,Nat.add_sub_add_left,Nat.add_sub_add_left,←Nat.sub_mul,←Nat.sub_mul] at he
    have hEq := Nat.eq_of_mul_eq_mul_right hb he
    have h := (hPos i).le
    change r i=q i+(r j₀-q j₀)
    omega
  have hSep (i j : Fin gs.length) (hij : i<j) : q i+w≤q j := by
    have h := List.pairwise_iff_getElem.mp hOrd _ _ i.isLt j.isLt hij
    rw [hR' i,hL j,hwAll i] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left h) hb
  have hFit (i : Fin gs.length) : 2*U≤q i ∧ q i+w≤3*U := by
    obtain ⟨hLo,hHi,_,_,_⟩ := hWin _ (List.getElem_mem i.isLt)
    rw [hL i] at hLo
    rw [hR' i,hwAll i] at hHi
    exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hLo) hb,
      Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left (by
        simpa only [show 2*U+U=3*U by omega] using hHi)) hb⟩
  have hShort : z.val.length<w*b := by
    have hWide := (hWin g₀ hg₀).2.2.2.2
    have hLT : T<g₀.frame.width := by
      have h := Nat.mul_le_mul_right (2*T+2) hb
      rw [Nat.one_mul] at h
      exact (show T<2*T+2 by omega).trans_le (h.trans hWide)
    have hs := g₀.padded_shorter hb hWord alt (hAlt'.trans_lt hLT)
    have he : g₀.hi-g₀.lo=w*b := by
      rw [←hjEq]
      change gs[j₀.val].hi-gs[j₀.val].lo=_
      rw [hR',hL,Nat.add_sub_add_left,←Nat.sub_mul]
    rw [he] at hs
    exact hs
  let grp : DiagonalSites p a pre R U :=
    ⟨W,gs,alt,z,w,q,hw,hShort,(fun i j hij => (Nat.lt_add_of_pos_right hw).trans_le (hSep i j hij)),
       hSep,hFit,hL,(fun i => (hR' i).trans (by rw [hwAll i])),
       (fun i => (hAlt alt).2.1 _ (List.getElem_mem i.isLt) g₀ hg₀)⟩
  exact ⟨grp,hCount⟩

end P13.OneHole
