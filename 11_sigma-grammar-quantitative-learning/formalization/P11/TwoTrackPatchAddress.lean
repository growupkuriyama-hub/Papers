import P11.TwoTrackVerifiedPackedWrite

/-! A caller need only supply j, plus a preserved register containing
the row capacity W-1. The actual controller computes the reverse
index itself before invoking the physical read-modify-write. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (Row Rows column Snapshot Jump nextLive Until)

structure AddressedPatch where
  patch : PatchSlots
  width : Fin slots
  widthAway : ∀ i, width≠patch.col i

def bodyPC (p : Fin 11) : Fin 13 := Fin.natAdd 2 p

private def renameJump (j : Jump 11) : Jump 13 :=
  match j with
  | .next p d => .next (bodyPC p) d
  | .accept => .accept
  | .reject => .reject

def addressedPatchDriver (r : AddressedPatch) (b : Bool) : Wide.Driver slots 13 1 where
  entry := 0
  cmd p :=
    if p=0 then ⟨.copy,r.width,r.patch.reverseIndex,false⟩
    else if p=1 then ⟨.subtract,r.patch.index,r.patch.reverseIndex,false⟩
    else (verifiedPatchDriver r.patch b).cmd ⟨p.val-2,by omega⟩
  branch p f x a :=
    if p=0 then .next 1 .stay
    else if p=1 then .next 2 .stay
    else renameJump ((verifiedPatchDriver r.patch b).branch ⟨p.val-2,by omega⟩ f x a)

def addressedPatchStop (p : Fin 13) : Bool := p==12

private theorem body_not_exit (p : Fin 11) (h : verifiedPatchStop p=false) :
    addressedPatchStop (bodyPC p)=false := by
  fin_cases p <;> simp_all [verifiedPatchStop,addressedPatchStop,bodyPC,Fin.natAdd]

private theorem body_patch_step {n : ℕ} (r : AddressedPatch) (b : Bool) (inp : Fin n → Bool)
    (s t : Snapshot slots 11 n) (a : Fin 1) (_ : verifiedPatchStop s.pc=false)
    (h : nextLive (verifiedPatchDriver r.patch b) inp s a=some t) :
    nextLive (addressedPatchDriver r b) inp (s.relabel bodyPC) a=some (t.relabel bodyPC) := by
  have hv : (bodyPC s.pc).val=2+s.pc.val := rfl
  have hn : bodyPC s.pc≠0 := by intro he; have := congrArg Fin.val he; omega
  have hn' : bodyPC s.pc≠1 := by intro he; have := congrArg Fin.val he; omega
  have hh : (⟨(bodyPC s.pc).val-2,by omega⟩ : Fin 11)=s.pc :=
    Fin.ext (by change (bodyPC s.pc).val-2=s.pc.val; omega)
  apply Wide.nextLive_relabel bodyPC _ _ h
  · simp only [addressedPatchDriver,if_neg hn,if_neg hn',hh]
  · intro d hd
    simp only [addressedPatchDriver,if_neg hn,if_neg hn',hh,renameJump,hd]

/-- A genuine two-command prelude prepares W-1-j, rather than
assuming a second independent, precomputed address. -/
theorem addressed_patch_until {n k : ℕ} (r : AddressedPatch) (b : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (xs : List (Row slots)) (x : Fin (2^k)) (j : Fin k)
    (hW : k≤xs.length) (hz : value (column (ev zero) xs)=0)
    (hj : value (column r.patch.index xs)=j.val)
    (hlim : value (column r.width xs)=xs.length-1)
    (hx : value (column r.patch.target xs)=x.val) :
    ∃ w ys, w.length≤2*xs.length+8 ∧
      Until (addressedPatchDriver r b) inp addressedPatchStop ⟨0,i,xs⟩ w ⟨12,i,ys⟩ ∧
      value (column r.patch.target ys)=(packedWrite x j b).val ∧
      ∀ p, p≠r.patch.index → p≠r.patch.mask → p≠r.patch.reverseIndex →
        p≠r.patch.copy → p≠r.patch.target → column p ys=column p xs := by
  let R := r.patch
  let u := (Wide.evaluate .copy r.width R.reverseIndex false xs).2
  let v := (Wide.evaluate .subtract R.index R.reverseIndex false u).2
  have huL : u.length=xs.length := Wide.eval_length ..
  have hvL : v.length=xs.length := (Wide.eval_length ..).trans huL
  have hdiff (p : Fin slots) (hne : p≠R.reverseIndex) : column p v=column p xs :=
    (Wide.other_column _ _ _ _ _ _ hne).trans (Wide.other_column _ _ _ _ _ _ hne)
  have hju : value (column R.index u)=j.val :=
    congrArg value (Wide.other_column _ _ _ _ _ _ (R.apart (by decide))) |>.trans hj
  have hrev : value (column R.reverseIndex u)=xs.length-1 :=
    congrArg value (Wide.copy_destination r.width R.reverseIndex false xs) |>.trans hlim
  have hA := Wide.subtract_value R.index R.reverseIndex false u
  change value (column R.reverseIndex v)+value (column R.index u)+Register.bit false =
    value (column R.reverseIndex u)+
      2^u.length*Register.bit (Wide.evaluate .subtract R.index R.reverseIndex false u).1 at hA
  rw [hju,hrev,huL] at hA
  have hlt : value (column R.reverseIndex v)<2^xs.length := by
    simpa only [column,List.length_map,hvL] using Counter.value_lt (column R.reverseIndex v)
  have hj' : j.val≤xs.length-1 := by have := j.isLt.trans_le hW; omega
  have hv : value (column R.reverseIndex v)=v.length-1-j.val := by
    rw [hvL]
    cases hf : (Wide.evaluate .subtract R.index R.reverseIndex false u).1 <;>
      simp only [hf,Register.bit,Bool.false_eq_true,if_false,if_true,
        Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hA <;> omega
  have hvZ : value (column (ev zero) v)=0 := by rw [hdiff _ (R.notZero _),hz]
  have hvJ : value (column R.index v)=j.val := by rw [hdiff _ (R.apart (by decide)),hj]
  have hvX : value (column R.target v)=x.val := by rw [hdiff _ (R.apart (by decide)),hx]
  obtain ⟨w,ys,hl,he,hval,hkeep⟩ := verified_patch_until R b inp i v x j
    (by rwa [hvL]) hvZ hvJ hv hvX
  have h0 : nextLive (addressedPatchDriver r b) inp ⟨0,i,xs⟩ 0=some ⟨1,i,u⟩ := rfl
  have h1 : nextLive (addressedPatchDriver r b) inp ⟨1,i,u⟩ 0=some ⟨2,i,v⟩ := rfl
  rw [hvL] at hl
  have hf : Until (addressedPatchDriver r b) inp addressedPatchStop
      (Snapshot.relabel bodyPC ⟨0,i,v⟩) (w++[]) ⟨12,i,ys⟩ :=
    Until.graft bodyPC body_not_exit (body_patch_step r b inp) he (.done rfl)
  refine ⟨0::0::(w++[]),ys,by simp; omega,.more rfl h0 (.more rfl h1 hf),hval,?_⟩
  intro p h1 h2 h3 h4 h5
  exact (hkeep p h1 h2 h3 h4 h5).trans (hdiff _ h3)

abbrev addressedPatchSize := 13*Wide.size slots

def addressedPatchCommand (r : AddressedPatch) (b : Bool) : Source addressedPatchSize 2 :=
  singleChoice (Wide.drive (addressedPatchDriver r b)) 2

def addressedPatchExit : Fin addressedPatchSize → Bool := Wide.nodeExit addressedPatchStop

def addressedPatchStart {n : ℕ} (r : AddressedPatch) (b : Bool) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config addressedPatchSize n :=
  Wide.driveStart (addressedPatchDriver r b) 0 i (2*(base+1)) t

def addressedPatchDone {n : ℕ} (r : AddressedPatch) (b : Bool) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config addressedPatchSize n :=
  Wide.driveStart (addressedPatchDriver r b) 12 i (2*(base+1)) t

/-- Fixed binary replay of the full read-modify-write. The reverse
index is derived from the read-only width register. -/
theorem addressed_patch_replay {n N base W k : ℕ} (r : AddressedPatch) (b : Bool)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W)
    (x : Fin (2^k)) (j : Fin k) (hW : k≤W)
    (hi : value (column r.patch.index B.rows)=j.val)
    (hr : value (column r.width B.rows)=W-1)
    (hx : value (column r.patch.target B.rows)=x.val) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤(2*W+8)*(4*(slots*W)+3) ∧
      FirstExit (addressedPatchCommand r b) inp addressedPatchExit
        (addressedPatchStart r b i base B.tape) w (addressedPatchDone r b i base V.tape) ∧
      BoundedTrace (addressedPatchCommand r b) inp (2*(base+1+C*W))
        (addressedPatchStart r b i base B.tape) w ∧
      value (column r.patch.target V.rows)=(packedWrite x j b).val ∧
      (∀ p, p≠r.patch.index → p≠r.patch.mask → p≠r.patch.reverseIndex → p≠r.patch.copy → p≠r.patch.target →
        column p V.rows=column p B.rows) := by
  obtain ⟨w,ws,hl,h,hvalue,hcols⟩ := addressed_patch_until r b inp i B.rows x j
    (by rwa [B.width]) B.zeroed hi (by rwa [B.width]) hx
  have hpos : 2*base+1+1=2*(base+1) := by omega
  have hend (U : ℕ) : 2*base+1+1+slots*U=2*(base+1+C*U) := by
    change 2*base+1+1+(2*C)*U=2*(base+1+C*U)
    ring
  obtain ⟨v,t,hcost,hs,hf,hrows,hframe⟩ := h.replay (2*base+1) B.tape B.leftPartner
    (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  rw [B.width] at hcost hframe hl
  rw [hpos] at hrows hf hs
  have hlen : ws.length=W := h.live.width.trans B.width
  have hmax : 2*(base+1)+slots*B.rows.length=2*(base+1+C*W) := by rw [←hpos,hend,B.width]
  rw [hmax] at hs
  obtain ⟨hret,hb⟩ := hf.singleChoice hs (0 : Fin 2)
  let V : Bank N base W := by
    refine ⟨t,ws,hlen,?_,?_,hrows,?_,?_,?_⟩
    · rw [hframe _ (.inl (by omega))]; exact B.left
    · rw [hframe _ (.inl le_rfl)]; exact B.leftPartner
    · rw [hlen,←hend,hframe _ (.inr (by omega)),hend]
      simpa only [B.width] using B.right
    · rw [hcols _ (r.patch.notZero _) (r.patch.notZero _) (r.patch.notZero _) (r.patch.notZero _) (r.patch.notZero _),B.zeroed]
    · rw [hcols _ (r.patch.notDim _) (r.patch.notDim _) (r.patch.notDim _) (r.patch.notDim _) (r.patch.notDim _),B.dimension]
  refine ⟨List.replicate v.length 0,V,?_,hret,hb,hvalue,hcols⟩
  rw [List.length_replicate]
  exact hcost.trans (Nat.mul_le_mul_right _ hl)

theorem addressed_patch_first_return {n N base W k : ℕ} (r : AddressedPatch) (b : Bool)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W)
    (x : Fin (2^k)) (j : Fin k) (hW : k≤W)
    (hi : value (column r.patch.index B.rows)=j.val)
    (hr : value (column r.width B.rows)=W-1)
    (hx : value (column r.patch.target B.rows)=x.val)
    {w : List (Fin 2)} {p : Config addressedPatchSize n}
    (h : FirstExit (addressedPatchCommand r b) inp addressedPatchExit
      (addressedPatchStart r b i base B.tape) w p) :
    ∃ V : Bank N base W, p=addressedPatchDone r b i base V.tape ∧
      value (column r.patch.target V.rows)=(packedWrite x j b).val ∧
      (∀ p, p≠r.patch.index → p≠r.patch.mask → p≠r.patch.reverseIndex → p≠r.patch.copy → p≠r.patch.target →
        column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,he,_,hv,hk⟩ := addressed_patch_replay r b inp i B x j hW hi hr hx
  exact ⟨V,h.same_result (fun x a d => by simp [addressedPatchCommand]) he,hv,hk⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
