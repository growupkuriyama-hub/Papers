import P13.PhysicalBitArithmeticLink

/-! Addressed bit arithmetic in any eight columns of one wider
bank. In particular a target configuration may occupy unused
columns while the source bit is being read. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

abbrev WideBitMathSize (C : ℕ) := 3*Wide.size C+5*Wide.size C

def wideMaskSlots {C : ℕ} (sel : Fin 8↪Fin C) : Fin 3↪Fin C := maskSlots.trans sel
def wideDivisionSlots {C : ℕ} (sel : Fin 8↪Fin C) : Fin 5↪Fin C := divisionSlots.trans sel

def wideBitMath {C : ℕ} (sel : Fin 8↪Fin C) : Source (WideBitMathSize C) 1 :=
  link (drive (liftDriver (wideMaskSlots sel) maskDriver)) (drive (liftDriver (wideDivisionSlots sel) divDriver))
    (nodeExit maskDone) (fun _ => (drive (liftDriver (wideDivisionSlots sel) divDriver)).initial)

def wideBitMathStart {C n : ℕ} (sel : Fin 8↪Fin C) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config (WideBitMathSize C) n :=
  mapConfig leftPC (driveStart (liftDriver (wideMaskSlots sel) maskDriver) 0 i (b+1) t)

def wideBitMathEnd {C n : ℕ} (sel : Fin 8↪Fin C) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    Config (WideBitMathSize C) n :=
  mapConfig rightPC (driveStart (liftDriver (wideDivisionSlots sel) divDriver) 4 i (b+1) t)

private theorem wide_untouched {C : ℕ} (sel : Fin 8↪Fin C) (p : Fin 8) (h : 3≤p.val) :
    sel p∉Set.range (wideMaskSlots sel) := by
  rintro ⟨v,he⟩
  have hv := congrArg Fin.val (sel.injective he)
  change v.val=p.val at hv
  have := v.isLt
  omega

private theorem outside_mask {C : ℕ} (sel : Fin 8↪Fin C) (p : Fin C) (h : p∉Set.range sel) :
    p∉Set.range (wideMaskSlots sel) := fun ⟨v,hv⟩ => h ⟨maskSlots v,hv⟩

private theorem outside_division {C : ℕ} (sel : Fin 8↪Fin C) (p : Fin C) (h : p∉Set.range sel) :
    p∉Set.range (wideDivisionSlots sel) := fun ⟨v,hv⟩ => h ⟨divisionSlots v,hv⟩

theorem wide_bit_math_first {C n : ℕ} (sel : Fin 8↪Fin C) (input : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row C)) (j : ℕ)
    (hZ : value (column (sel 0) ws)=0) (hI : value (column (sel 1) ws)=j)
    (hM : value (column (sel 2) ws)=1) (hQ : value (column (sel 5) ws)=0) (hOne : value (column (sel 6) ws)=1)
    (hFit : j<ws.length) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hr : t (b+1+C*ws.length)=marker) :
    let a := value (column (sel 3) ws)
    let d := 2^j
    let U := 4*(C*ws.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row C)),
      as.length≤(2*j+1)*U+1+(4*(a/d)+2)*U ∧
      BoundedTrace (wideBitMath sel) input (b+1+C*ws.length) (wideBitMathStart sel i b t) as ∧
      FirstExit (wideBitMath sel) input (secondExit (nodeExit divDone)) (wideBitMathStart sel i b t) as (wideBitMathEnd sel i b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column (sel 3) out)=a%d ∧ value (column (sel 5) out)=a/d ∧
      value (column (sel 2) out)=d ∧
      column (sel 7) out=column (sel 7) ws ∧
      (∀ p,p∉Set.range sel → column p out=column p ws) ∧
      (∀ k,k≤b ∨ b+C*ws.length<k → u k=t k) := by
  let a := value (column (sel 3) ws)
  let d := 2^j
  obtain ⟨mid,hMask,hMaskVal,_,hMaskFrame⟩ :=
    mask_until_embedded (wideMaskSlots sel) input i ws j hZ hI hM hFit
  change value (column (sel 2) mid)=d at hMaskVal
  have hMidLen : mid.length=ws.length := hMask.live.width
  obtain ⟨as,v,hT,hSp,hA,hw',hF⟩ := hMask.replay b t hl hw hr
  rw [List.length_replicate] at hT
  change (∀ k,k≤b ∨ b+C*ws.length<k → v k=t k) at hF
  have hl' : v b=marker := (hF b (.inl le_rfl)).trans hl
  have hr' : v (b+1+C*mid.length)=marker := by rw [hMidLen,hF _ (.inr (by omega)),hr]
  have hA' : value (column (sel 3) mid)=a := congrArg value (hMaskFrame (sel 3) (wide_untouched sel 3 (by decide)))
  have hQ' : value (column (sel 5) mid)=0 :=
    (congrArg value (hMaskFrame (sel 5) (wide_untouched sel 5 (by decide)))).trans hQ
  have hOne' : value (column (sel 6) mid)=1 :=
    (congrArg value (hMaskFrame (sel 6) (wide_untouched sel 6 (by decide)))).trans hOne
  have haCap : a<2^ws.length := by simpa only [a,column,List.length_map] using Counter.value_lt (column (sel 3) ws)
  have hDivCap : value (column ((wideDivisionSlots sel) 3) mid)+value (column ((wideDivisionSlots sel) 1) mid)/value (column ((wideDivisionSlots sel) 0) mid)
      <2^mid.length := by
    change value (column (sel 5) mid)+value (column (sel 3) mid)/value (column (sel 2) mid)<2^mid.length
    rw [hQ',hA',hMaskVal,hMidLen,Nat.zero_add]
    exact (Nat.div_le_self ..).trans_lt haCap
  obtain ⟨out,hDiv,hRem,hQuot,hDS,_,hDF⟩ := division_until_embedded (wideDivisionSlots sel) input i mid
    (by change 0<value (column (sel 2) mid); rw [hMaskVal]; exact Nat.two_pow_pos j) hOne' hDivCap
  change value (column (sel 3) mid)=a at hA'
  change Until _ _ _ _ (List.replicate
    (4*(value (column (sel 3) mid)/value (column (sel 2) mid))+2) 0) _ at hDiv
  rw [hA',hMaskVal] at hDiv
  have hTotal : out.length=ws.length := hDiv.live.width.trans hMidLen
  change value (column (sel 3) out)=value (column (sel 3) mid)%value (column (sel 2) mid) at hRem
  change value (column (sel 5) out)=value (column (sel 5) mid)+value (column (sel 3) mid)/value (column (sel 2) mid) at hQuot
  change column (sel 2) out=column (sel 2) mid at hDS
  rw [hA',hMaskVal] at hRem
  rw [hQ',hA',hMaskVal,Nat.zero_add] at hQuot
  obtain ⟨bs,u,hTime,hSpace,hRead,hRows,hFR⟩ := hDiv.replay b v hl' hw' hr'
  rw [List.length_replicate,hMidLen] at hTime
  change BoundedTrace _ _ (b+1+C*mid.length) _ _ at hSpace
  rw [hMidLen] at hSpace
  let resume := fun (_ : Fin (3*Wide.size C)) => (drive (liftDriver (wideDivisionSlots sel) divDriver)).initial
  have he : resumeConfig resume (driveStart (liftDriver (wideMaskSlots sel) maskDriver) 2 i (b+1) v)=
      driveStart (liftDriver (wideDivisionSlots sel) divDriver) 0 i (b+1) v := rfl
  obtain ⟨hB,hR⟩ := hA.chain_bounded (drive (liftDriver (wideMaskSlots sel) maskDriver)) (drive (liftDriver (wideDivisionSlots sel) divDriver))
    (nodeExit maskDone) resume input (0 : Fin 1) hSp (he.symm ▸ hSpace)
  have hE := linked_first_exit (drive (liftDriver (wideMaskSlots sel) maskDriver)) (drive (liftDriver (wideDivisionSlots sel) divDriver))
    (nodeExit maskDone) (nodeExit divDone) resume input (0 : Fin 1) hA (he.symm ▸ hRead)
  refine ⟨as++0::bs,u,out,?_,hB,hE,hRows,hTotal,hRem,hQuot,(congrArg value hDS).trans hMaskVal,?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons]
    change as.length≤(2*j+1)*(4*(C*ws.length)+3) at hT
    change as.length+(bs.length+1)≤(2*j+1)*(4*(C*ws.length)+3)+1+(4*(a/d)+2)*(4*(C*ws.length)+3)
    calc
      _ = (as.length+1)+bs.length := by omega
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_right hT 1) hTime
  · have hN : sel 7∉Set.range (wideDivisionSlots sel) := by
      rintro ⟨r,h⟩
      have h' := congrArg Fin.val (sel.injective h)
      change r.val+2=7 at h'
      have := r.isLt
      omega
    exact (hDF (sel 7) hN).trans (hMaskFrame (sel 7) (wide_untouched sel 7 (by decide)))
  · intro p hp
    exact (hDF p (outside_division sel p hp)).trans (hMaskFrame p (outside_mask sel p hp))
  · intro k hk
    exact (hFR k (by simpa only [hMidLen] using hk)).trans (hF k hk)

end P13.Diagnostics.Indexed.PhysicalAdapter
