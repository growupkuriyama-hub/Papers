import P11.TwoTrackSelectRegisterBit

/-! Build a one-bit mask by a checked countdown and a sequence of
literal doubling sweeps. The untrusted contents of the destination
are erased before the first value of the invariant is established. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (Row Rows column)

def maskReset (mask : Fin slots) : Wide.Command slots := ⟨.copy,ev zero,mask,false⟩
def maskOne (mask : Fin slots) : Wide.Command slots := ⟨.add,ev zero,mask,true⟩

def bitMaskDriver (ctr mask : Fin slots) : Wide.Driver slots 5 1 where
  entry := 0
  cmd p := if p=0 then maskReset mask else if p=1 then maskOne mask else
    if p=2 then shiftDec ctr else shiftLeft mask
  branch p f _ _ :=
    if p=0 then .next 1 .stay else if p=1 then .next 2 .stay
    else if p=2 then .next (if f then 4 else 3) .stay else .next 2 .stay

def bitMaskStop (p : Fin 5) : Bool := p==4

private theorem mask_countdown {n : ℕ} (ctr mask : Fin slots) (hzc : ev zero≠ctr)
    (hzm : ev zero≠mask) (hcm : ctr≠mask) (inp : Fin n → Bool) (i : Fin (n+2))
    (xs : List (Row slots)) (level j : ℕ)
    (hz : value (column (ev zero) xs)=0) (hctr : value (column ctr xs)=j)
    (hm : value (column mask xs)=2^level) (hfit : level+j<xs.length) :
    ∃ w ys, w.length≤2*j+1 ∧
      Wide.Until (bitMaskDriver ctr mask) inp bitMaskStop ⟨2,i,xs⟩ w ⟨4,i,ys⟩ ∧
      value (column mask ys)=2^(level+j) ∧
      ∀ p, p≠ctr → p≠mask → column p ys=column p xs := by
  induction j generalizing level xs with
  | zero =>
    let ys := ((shiftDec ctr).effect xs).2
    have hf : ((shiftDec ctr).effect xs).1=true :=
      (Wide.bank_borrow_iff (ev zero) ctr xs hz).mpr hctr
    have hs : Wide.nextLive (bitMaskDriver ctr mask) inp ⟨2,i,xs⟩ 0=some ⟨4,i,ys⟩ := by
      simp [Wide.nextLive,bitMaskDriver,hf,ys,move]
    exact ⟨[0],ys,by simp,.more rfl hs (.done rfl),
      (congrArg value (Wide.other_column _ _ _ _ _ _ hcm.symm)).trans hm,
      fun p hp _ => Wide.other_column _ _ _ _ _ _ hp⟩
  | succ j ih =>
    let ys := ((shiftDec ctr).effect xs).2
    let zs := ((shiftLeft mask).effect ys).2
    have hf : ((shiftDec ctr).effect xs).1=false := by
      cases h : ((shiftDec ctr).effect xs).1
      · rfl
      · have h₀ := (Wide.bank_borrow_iff (ev zero) ctr xs hz).mp h
        omega
    have hd := Wide.subtract_value (ev zero) ctr true xs
    change value (column ctr ys)+value (column (ev zero) xs)+Register.bit true =
      value (column ctr xs)+2^xs.length*Register.bit ((shiftDec ctr).effect xs).1 at hd
    simp only [hz,hctr,hf,Register.bit,if_true,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero] at hd
    have hkeep (p : Fin slots) (hp : p≠ctr) (hq : p≠mask) :
        column p zs=column p xs :=
      (Wide.other_column _ _ _ _ _ _ hq).trans (Wide.other_column _ _ _ _ _ _ hp)
    have hy₁ : ys.length=xs.length := Wide.eval_length ..
    have hy₂ : zs.length=ys.length := Wide.eval_length ..
    have hctr' : value (column ctr zs)=j := by
      rw [show column ctr zs=column ctr ys from Wide.other_column _ _ _ _ _ _ hcm]
      omega
    have hz' : value (column (ev zero) zs)=0 := by rw [hkeep _ hzc hzm,hz]
    have hmaskY : value (column mask ys)=2^level :=
      (congrArg value (Wide.other_column _ _ _ _ _ _ hcm.symm)).trans hm
    have hpow : 2*2^level=2^(level+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    have hm' : value (column mask zs)=2^(level+1) := by
      change value (column mask ((shiftLeft mask).effect ys).2)=_
      rw [(shift_value mask ys).1,hmaskY,hpow,hy₁,Nat.mod_eq_of_lt]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hb : level+1+j<zs.length := by rw [hy₂,hy₁]; omega
    obtain ⟨w,V,hl,hu,hmask,hframe⟩ := ih zs (level+1) hz' hctr' hm' hb
    have h₀ : Wide.nextLive (bitMaskDriver ctr mask) inp ⟨2,i,xs⟩ 0=some ⟨3,i,ys⟩ := by
      simp [Wide.nextLive,bitMaskDriver,hf,ys,move]
    have h₁ : Wide.nextLive (bitMaskDriver ctr mask) inp ⟨3,i,ys⟩ 0=some ⟨2,i,zs⟩ := by
      simp [Wide.nextLive,bitMaskDriver,zs,move]
    refine ⟨0::0::w,V,by simp; omega,.more rfl h₀ (.more rfl h₁ hu),?_,?_⟩
    · rwa [show level+1+j=level+(j+1) by omega] at hmask
    · intro p hp hq
      exact (hframe p hp hq).trans (hkeep p hp hq)

theorem bit_mask_until {n : ℕ} (ctr mask : Fin slots) (hzc : ev zero≠ctr)
    (hzm : ev zero≠mask) (hcm : ctr≠mask) (inp : Fin n → Bool) (i : Fin (n+2))
    (xs : List (Row slots)) (j : ℕ)
    (hz : value (column (ev zero) xs)=0) (hctr : value (column ctr xs)=j)
    (hfit : j<xs.length) :
    ∃ w ys, w.length≤2*j+3 ∧
      Wide.Until (bitMaskDriver ctr mask) inp bitMaskStop ⟨0,i,xs⟩ w ⟨4,i,ys⟩ ∧
      value (column mask ys)=2^j ∧
      ∀ p, p≠ctr → p≠mask → column p ys=column p xs := by
  let ys := ((maskReset mask).effect xs).2
  let zs := ((maskOne mask).effect ys).2
  have hyL : ys.length=xs.length := Wide.eval_length ..
  have hzL : zs.length=ys.length := Wide.eval_length ..
  have hkeep (p : Fin slots) (hp : p≠mask) : column p zs=column p xs :=
    (Wide.other_column _ _ _ _ _ _ hp).trans (Wide.other_column _ _ _ _ _ _ hp)
  have hmaskY : value (column mask ys)=0 :=
    (congrArg value (Wide.copy_destination (ev zero) mask false xs)).trans hz
  have hzeroY : value (column (ev zero) ys)=0 :=
    (congrArg value (Wide.other_column _ _ _ _ _ _ hzm)).trans hz
  have ha := Wide.add_value (ev zero) mask true ys
  change value (column mask zs)+2^ys.length*Register.bit ((maskOne mask).effect ys).1 =
    value (column mask ys)+value (column (ev zero) ys)+Register.bit true at ha
  rw [hmaskY,hzeroY] at ha
  have hlarge : 1<2^ys.length := by
    change (2:ℕ)^0 < 2^ys.length
    exact Nat.pow_lt_pow_right (by decide) (by rw [hyL]; omega)
  have hv : value (column mask zs)=1 := by
    cases hh : ((maskOne mask).effect ys).1 <;> rw [hh] at ha <;>
      simp [Register.bit] at ha <;> omega
  have h₀ : Wide.nextLive (bitMaskDriver ctr mask) inp ⟨0,i,xs⟩ 0=some ⟨1,i,ys⟩ := by
    simp [Wide.nextLive,bitMaskDriver,ys,move]
  have h₁ : Wide.nextLive (bitMaskDriver ctr mask) inp ⟨1,i,ys⟩ 0=some ⟨2,i,zs⟩ := by
    simp [Wide.nextLive,bitMaskDriver,zs,move]
  obtain ⟨w,V,hLen,hUntil,hV,hFrame⟩ := mask_countdown ctr mask hzc hzm hcm inp i zs 0 j
    (by rw [hkeep _ hzm,hz]) (by rw [hkeep _ hcm,hctr]) hv (by rwa [Nat.zero_add,hzL,hyL])
  refine ⟨0::0::w,V,by simp; omega,.more rfl h₀ (.more rfl h₁ hUntil),?_,?_⟩
  · simpa only [Nat.zero_add] using hV
  · intro p hp hq
    exact (hFrame p hp hq).trans (hkeep p hq)

abbrev bitMaskSize := 5*Wide.size slots

def bitMaskCommand (ctr mask : Fin slots) : Source bitMaskSize 2 :=
  singleChoice (Wide.drive (bitMaskDriver ctr mask)) 2

def bitMaskExit : Fin bitMaskSize → Bool := Wide.nodeExit bitMaskStop

def bitMaskStart {n : ℕ} (ctr mask : Fin slots) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config bitMaskSize n := Wide.driveStart (bitMaskDriver ctr mask) 0 i (2*(b+1)) t

def bitMaskDone {n : ℕ} (ctr mask : Fin slots) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config bitMaskSize n := Wide.driveStart (bitMaskDriver ctr mask) 4 i (2*(b+1)) t

/-- Exact literal replay, with no overflow and no changes to the
target data word or to any unrelated live column. -/
theorem bit_mask_replay {n N b W : ℕ} (ctr mask : Fin slots)
    (hzc : ev zero≠ctr) (hzm : ev zero≠mask) (hNc : ev dim≠ctr) (hNm : ev dim≠mask)
    (hcm : ctr≠mask) (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W)
    (j : ℕ) (hj : j<W) (hc : value (column ctr B.rows)=j) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤(2*j+3)*(4*(slots*W)+3) ∧
      FirstExit (bitMaskCommand ctr mask) inp bitMaskExit (bitMaskStart ctr mask i b B.tape) w
        (bitMaskDone ctr mask i b V.tape) ∧
      BoundedTrace (bitMaskCommand ctr mask) inp (2*(b+1+C*W)) (bitMaskStart ctr mask i b B.tape) w ∧
      value (column mask V.rows)=2^j ∧
      (∀ p, p≠ctr → p≠mask → column p V.rows=column p B.rows) := by
  obtain ⟨w,ws,hl,h,hvalue,hcols⟩ :=
    bit_mask_until ctr mask hzc hzm hcm inp i B.rows j B.zeroed hc (by rwa [B.width])
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend (U : ℕ) : 2*b+1+1+slots*U=2*(b+1+C*U) := by
    change 2*b+1+1+(2*C)*U=2*(b+1+C*U)
    ring
  obtain ⟨v,t,hcost,hs,hf,hrows,hframe⟩ := h.replay (2*b+1) B.tape B.leftPartner
    (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  rw [B.width] at hcost hframe
  rw [hpos] at hrows hf hs
  have hlen : ws.length=W := h.live.width.trans B.width
  have hmax : 2*(b+1)+slots*B.rows.length=2*(b+1+C*W) := by rw [←hpos,hend,B.width]
  rw [hmax] at hs
  obtain ⟨hret,hb⟩ := hf.singleChoice hs (0 : Fin 2)
  let V : Bank N b W := by
    refine ⟨t,ws,hlen,?_,?_,hrows,?_,?_,?_⟩
    · rw [hframe _ (.inl (by omega))]; exact B.left
    · rw [hframe _ (.inl le_rfl)]; exact B.leftPartner
    · rw [hlen,←hend,hframe _ (.inr (by omega)),hend]
      simpa only [B.width] using B.right
    · rw [hcols _ hzc hzm,B.zeroed]
    · rw [hcols _ hNc hNm,B.dimension]
  refine ⟨List.replicate v.length 0,V,?_,hret,hb,hvalue,hcols⟩
  rw [List.length_replicate]
  exact hcost.trans (Nat.mul_le_mul_right _ hl)

theorem bit_mask_first_return {n N b W : ℕ} (ctr mask : Fin slots)
    (hzc : ev zero≠ctr) (hzm : ev zero≠mask) (hNc : ev dim≠ctr) (hNm : ev dim≠mask)
    (hcm : ctr≠mask) (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W)
    (j : ℕ) (hj : j<W) (hc : value (column ctr B.rows)=j)
    {w : List (Fin 2)} {p : Config bitMaskSize n}
    (h : FirstExit (bitMaskCommand ctr mask) inp bitMaskExit (bitMaskStart ctr mask i b B.tape) w p) :
    ∃ V : Bank N b W, p=bitMaskDone ctr mask i b V.tape ∧
      value (column mask V.rows)=2^j ∧
      (∀ p, p≠ctr → p≠mask → column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,he,_,hv,hk⟩ := bit_mask_replay ctr mask hzc hzm hNc hNm hcm inp i B j hj hc
  exact ⟨V,h.same_result (fun x a d => by simp [bitMaskCommand]) he,hv,hk⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
