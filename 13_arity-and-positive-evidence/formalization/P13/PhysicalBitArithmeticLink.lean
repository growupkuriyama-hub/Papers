import P13.PhysicalEmbeddedArithmetic
import P13.PhysicalFirstExitLink

/-! One physical program calculates the power mask and performs
the division on the same bank. The word to be examined is a
scratch copy, and a separate fifth column holds the quotient. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter

open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def maskSlots : Fin 3↪Fin 8 :=
  ⟨Fin.castLE (show 3≤8 by decide),Fin.castLE_injective (show 3≤8 by decide)⟩

def divisionSlots : Fin 5↪Fin 8 :=
  ⟨fun i => ⟨i.val+2,by have := i.isLt; omega⟩,by intro i j h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; exact this)⟩

abbrev bitMathWidth := 3*Wide.size 8 + 5*Wide.size 8

def bitMath : Source bitMathWidth 1 :=
  link (drive (liftDriver maskSlots maskDriver)) (drive (liftDriver divisionSlots divDriver))
    (nodeExit maskDone) (fun _ => (drive (liftDriver divisionSlots divDriver)).initial)

def bitMathStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config bitMathWidth n :=
  mapConfig leftPC (driveStart (liftDriver maskSlots maskDriver) 0 i (b+1) t)

def bitMathEnd {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config bitMathWidth n :=
  mapConfig rightPC (driveStart (liftDriver divisionSlots divDriver) 4 i (b+1) t)

private theorem untouched (k : Fin 8) (h : 3≤k.val) : k∉Set.range maskSlots := by
  rintro ⟨v,he⟩
  have hv : k.val=v.val := (congrArg Fin.val he).symm
  have := v.isLt
  omega

theorem bitMath_replay {n : ℕ} (input : Fin n→Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 8)) (j : ℕ)
    (hZ : value (column 0 ws)=0) (hI : value (column 1 ws)=j)
    (hM : value (column 2 ws)=1) (hQ : value (column 5 ws)=0) (hOne : value (column 6 ws)=1)
    (hFit : j<ws.length) (hl : t b=marker) (hw : Rows t (b+1) ws)
    (hr : t (b+1+8*ws.length)=marker) :
    let a := value (column 3 ws)
    let d := 2^j
    let U := 4*(8*ws.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ→Symbol) (out : List (Row 8)),
      as.length≤(2*j+1)*U+1+(4*(a/d)+2)*U ∧
      BoundedTrace bitMath input (b+1+8*ws.length) (bitMathStart i b t) as ∧
      FirstExit bitMath input (secondExit (nodeExit divDone)) (bitMathStart i b t) as (bitMathEnd i b u) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      value (column 3 out)=a%d ∧ value (column 5 out)=a/d ∧
      value (column 2 out)=d ∧
      column 7 out=column 7 ws ∧
      (∀ k,k≤b ∨ b+8*ws.length<k → u k=t k) := by
  let a := value (column 3 ws)
  let d := 2^j
  obtain ⟨mid,hMask,hMaskVal,_,hMaskFrame⟩ :=
    mask_until_embedded maskSlots input i ws j hZ hI hM hFit
  change value (column 2 mid)=d at hMaskVal
  have hMidLen : mid.length=ws.length := hMask.live.width
  obtain ⟨as,v,hT,hSp,hA,hw',hF⟩ := hMask.replay b t hl hw hr
  rw [List.length_replicate] at hT
  change (∀ k,k≤b ∨ b+8*ws.length<k → v k=t k) at hF
  have hl' : v b=marker := (hF b (.inl le_rfl)).trans hl
  have hr' : v (b+1+8*mid.length)=marker := by rw [hMidLen,hF _ (.inr (by omega)),hr]
  have hA' : value (column 3 mid)=a := congrArg value (hMaskFrame 3 (untouched 3 (by decide)))
  have hQ' : value (column 5 mid)=0 :=
    (congrArg value (hMaskFrame 5 (untouched 5 (by decide)))).trans hQ
  have hOne' : value (column 6 mid)=1 :=
    (congrArg value (hMaskFrame 6 (untouched 6 (by decide)))).trans hOne
  have haCap : a<2^ws.length := by simpa only [a,column,List.length_map] using Counter.value_lt (column 3 ws)
  have hDivCap : value (column (divisionSlots 3) mid)+value (column (divisionSlots 1) mid)/value (column (divisionSlots 0) mid)
      <2^mid.length := by
    change value (column 5 mid)+value (column 3 mid)/value (column 2 mid)<2^mid.length
    rw [hQ',hA',hMaskVal,hMidLen,Nat.zero_add]
    exact (Nat.div_le_self ..).trans_lt haCap
  obtain ⟨out,hDiv,hRem,hQuot,hDS,_,hDF⟩ := division_until_embedded divisionSlots input i mid
    (by change 0<value (column 2 mid); rw [hMaskVal]; exact Nat.two_pow_pos j) hOne' hDivCap
  change value (column 3 mid)=a at hA'
  change Until _ _ _ _ (List.replicate
    (4*(value (column 3 mid)/value (column 2 mid))+2) 0) _ at hDiv
  rw [hA',hMaskVal] at hDiv
  have hTotal : out.length=ws.length := hDiv.live.width.trans hMidLen
  change value (column 3 out)=value (column 3 mid)%value (column 2 mid) at hRem
  change value (column 5 out)=value (column 5 mid)+value (column 3 mid)/value (column 2 mid) at hQuot
  change column 2 out=column 2 mid at hDS
  rw [hA',hMaskVal] at hRem
  rw [hQ',hA',hMaskVal,Nat.zero_add] at hQuot
  obtain ⟨bs,u,hTime,hSpace,hRead,hRows,hFR⟩ := hDiv.replay b v hl' hw' hr'
  rw [List.length_replicate,hMidLen] at hTime
  change BoundedTrace _ _ (b+1+8*mid.length) _ _ at hSpace
  rw [hMidLen] at hSpace
  let resume := fun (_ : Fin (3*Wide.size 8)) => (drive (liftDriver divisionSlots divDriver)).initial
  have he : resumeConfig resume (driveStart (liftDriver maskSlots maskDriver) 2 i (b+1) v)=
      driveStart (liftDriver divisionSlots divDriver) 0 i (b+1) v := rfl
  obtain ⟨hB,hR⟩ := hA.chain_bounded (drive (liftDriver maskSlots maskDriver)) (drive (liftDriver divisionSlots divDriver))
    (nodeExit maskDone) resume input (0 : Fin 1) hSp (he.symm ▸ hSpace)
  have hE := linked_first_exit (drive (liftDriver maskSlots maskDriver)) (drive (liftDriver divisionSlots divDriver))
    (nodeExit maskDone) (nodeExit divDone) resume input (0 : Fin 1) hA (he.symm ▸ hRead)
  refine ⟨as++0::bs,u,out,?_,hB,hE,hRows,hTotal,hRem,hQuot,(congrArg value hDS).trans hMaskVal,?_,?_⟩
  · simp only [List.length_append,List.length_cons]
    change as.length≤(2*j+1)*(4*(8*ws.length)+3) at hT
    change as.length+(bs.length+1)≤(2*j+1)*(4*(8*ws.length)+3)+1+(4*(a/d)+2)*(4*(8*ws.length)+3)
    calc
      _ = (as.length+1)+bs.length := by omega
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_right hT 1) hTime
  · have hN : (7 : Fin 8)∉Set.range divisionSlots := by
      rintro ⟨r,h⟩
      have h' : r.val+2=7 := congrArg Fin.val h
      have := r.isLt
      omega
    exact (hDF 7 hN).trans (hMaskFrame 7 (untouched 7 (by decide)))
  · intro k hk
    exact (hFR k (by simpa only [hMidLen] using hk)).trans (hF k hk)

end P13.Diagnostics.Indexed.PhysicalAdapter
