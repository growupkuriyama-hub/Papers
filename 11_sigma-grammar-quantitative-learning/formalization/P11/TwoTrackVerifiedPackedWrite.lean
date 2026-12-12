import P11.TwoTrackControllerGraft
import P11.TwoTrackPackedWriteCommand
import P11.TwoTrackPackedWriteMask
import Mathlib.Tactic.FinCases

/-! One fixed command generates its own mask, reads its own old bit
from a preserved copy, and changes the actual packed work word.
The two input scratch counters carry j and W-1-j. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (Row Rows column Snapshot Jump nextLive Until)

structure PatchSlots where
  col : Fin 5 → Fin slots
  injective : Function.Injective col
  notZero : ∀ i, ev zero≠col i
  notDim : ∀ i, ev dim≠col i

abbrev PatchSlots.index (r : PatchSlots) := r.col 0
abbrev PatchSlots.mask (r : PatchSlots) := r.col 1
abbrev PatchSlots.reverseIndex (r : PatchSlots) := r.col 2
abbrev PatchSlots.copy (r : PatchSlots) := r.col 3
abbrev PatchSlots.target (r : PatchSlots) := r.col 4

theorem PatchSlots.apart (r : PatchSlots) {i j : Fin 5} (h : i≠j) :
    r.col i≠r.col j := fun he => h (r.injective he)

def maskPC (p : Fin 5) : Fin 11 := Fin.castLE (by decide) p
def selectPC (p : Fin 5) : Fin 11 := Fin.castLE (by decide) (Fin.natAdd 5 p)

private def Jump.map {k l : ℕ} (f : Fin k → Fin l) : Jump k → Jump l
  | .next p d => .next (f p) d
  | .accept => .accept
  | .reject => .reject

def verifiedPatchDriver (r : PatchSlots) (b : Bool) : Wide.Driver slots 11 1 where
  entry := 0
  cmd p :=
    if hm : p.val<4 then (bitMaskDriver r.index r.mask).cmd ⟨p.val,by omega⟩
    else if p=4 then ⟨.copy,r.target,r.copy,false⟩
    else if hs : p.val<8 then (selectBitDriver r.reverseIndex r.copy).cmd ⟨p.val-5,by omega⟩
    else Wide.bitPatch r.mask r.target (p==9) b
  branch p f x a :=
    if hm : p.val<4 then Jump.map maskPC
      ((bitMaskDriver r.index r.mask).branch ⟨p.val,by omega⟩ f x a)
    else if p=4 then .next 5 .stay
    else if hs : p.val<8 then Jump.map selectPC
      ((selectBitDriver r.reverseIndex r.copy).branch ⟨p.val-5,by omega⟩ f x a)
    else .next 10 .stay

def verifiedPatchStop (p : Fin 11) : Bool := p==10

private theorem mask_patch_step (r : PatchSlots) (b : Bool) {n : ℕ} (inp : Fin n → Bool)
    (s t : Snapshot slots 5 n) (a : Fin 1) (hs : bitMaskStop s.pc=false)
    (h : nextLive (bitMaskDriver r.index r.mask) inp s a=some t) :
    nextLive (verifiedPatchDriver r b) inp (s.relabel maskPC) a=some (t.relabel maskPC) := by
  have hpc : s.pc.val<4 := by
    rcases s with ⟨p,i,xs⟩
    fin_cases p <;> simp_all [bitMaskStop]
  apply Wide.nextLive_relabel maskPC _ _ h
  · simp [verifiedPatchDriver,maskPC,hpc,Fin.castLE]
  · intro d hd
    simp [verifiedPatchDriver,maskPC,hpc,Fin.castLE,hd,Jump.map]

private theorem select_patch_step (r : PatchSlots) (b : Bool) {n : ℕ} (inp : Fin n → Bool)
    (s t : Snapshot slots 5 n) (a : Fin 1) (hs : selectBitStop s.pc=false)
    (h : nextLive (selectBitDriver r.reverseIndex r.copy) inp s a=some t) :
    nextLive (verifiedPatchDriver r b) inp (s.relabel selectPC) a=some (t.relabel selectPC) := by
  have hpc : s.pc.val<3 := by
    rcases s with ⟨p,i,xs⟩
    fin_cases p <;> simp_all [selectBitStop]
  have vl : (selectPC s.pc).val=5+s.pc.val := rfl
  have hn : ¬(selectPC s.pc).val<4 := by omega
  have hne : selectPC s.pc≠4 := by intro h; have := congrArg Fin.val h; omega
  have hh : (selectPC s.pc).val<8 := by omega
  have hrestore : (⟨(selectPC s.pc).val-5,by omega⟩ : Fin 5)=s.pc := Fin.ext (by change (selectPC s.pc).val-5=s.pc.val; omega)
  apply Wide.nextLive_relabel selectPC _ _ h
  · simp only [verifiedPatchDriver, dif_neg hn, if_neg hne, dif_pos hh,hrestore]
  · intro d hd
    simp only [verifiedPatchDriver,dif_neg hn,if_neg hne,dif_pos hh,hrestore,hd,Jump.map]

private theorem mask_not_exit (p : Fin 5) : verifiedPatchStop (maskPC p)=false := by
  fin_cases p <;> decide

private theorem select_not_exit (p : Fin 5) : verifiedPatchStop (selectPC p)=false := by
  fin_cases p <;> decide

private theorem enter_read {n : ℕ} (r : PatchSlots) (b : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (xs : List (Row slots)) :
    nextLive (verifiedPatchDriver r b) inp ⟨4,i,xs⟩ 0 =
      some ⟨5,i,(Wide.evaluate .copy r.target r.copy false xs).2⟩ := by
  rfl

private theorem exit_write {n : ℕ} (r : PatchSlots) (b f : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (xs : List (Row slots)) :
    nextLive (verifiedPatchDriver r b) inp ⟨selectPC (if f then 4 else 3),i,xs⟩ 0 =
      some ⟨10,i,(Wide.bitPatch r.mask r.target f b).effect xs |>.2⟩ := by
  cases f <;> rfl

/-- The controller uses the bit read from a copy, not an externally
supplied old flag. It preserves the source word until the final sweep. -/
theorem verified_patch_until {n k : ℕ} (r : PatchSlots) (b : Bool) (inp : Fin n → Bool)
    (i : Fin (n+2)) (xs : List (Row slots)) (x : Fin (2^k)) (j : Fin k)
    (hW : k≤xs.length) (hz : value (column (ev zero) xs)=0)
    (hctr : value (column r.index xs)=j.val)
    (hrev : value (column r.reverseIndex xs)=xs.length-1-j.val)
    (hx : value (column r.target xs)=x.val) :
    ∃ w ys, w.length≤2*xs.length+6 ∧
      Until (verifiedPatchDriver r b) inp verifiedPatchStop ⟨0,i,xs⟩ w ⟨10,i,ys⟩ ∧
      value (column r.target ys)=(packedWrite x j b).val ∧
      ∀ p, p≠r.index → p≠r.mask → p≠r.reverseIndex → p≠r.copy → p≠r.target →
        column p ys=column p xs := by
  have hj : j.val<xs.length := j.isLt.trans_le hW
  obtain ⟨wm,u,hmL,hmRun,hmV,hmF⟩ := bit_mask_until r.index r.mask
    (r.notZero _) (r.notZero _) (r.apart (by decide)) inp i xs j.val hz hctr hj
  let v := (Wide.evaluate .copy r.target r.copy false u).2
  have huL : u.length=xs.length := hmRun.live.width
  have hvL : v.length=xs.length := (Wide.eval_length ..).trans huL
  have hvF (p : Fin slots) (hi : p≠r.index) (hm : p≠r.mask) (hc : p≠r.copy) :
      column p v=column p xs := (Wide.other_column _ _ _ _ _ _ hc).trans (hmF p hi hm)
  have hvX : value (column r.target v)=x.val := by
    rw [hvF _ (r.apart (by decide)) (r.apart (by decide)) (r.apart (by decide)),hx]
  have hvR : value (column r.reverseIndex v)=xs.length-1-j.val := by
    rw [hvF _ (r.apart (by decide)) (r.apart (by decide)) (r.apart (by decide)),hrev]
  have hvM : value (column r.mask v)=2^j.val :=
    (congrArg value (Wide.other_column _ _ _ _ _ _ (r.apart (by decide)))).trans hmV
  have hvC : value (column r.copy v)=x.val := by
    change value (column r.copy (Wide.evaluate .copy r.target r.copy false u).2)=_
    rw [Wide.copy_destination,hmF _ (r.apart (by decide)) (r.apart (by decide)),hx]
  have hvZ : value (column (ev zero) v)=0 := by rw [hvF _ (r.notZero _) (r.notZero _) (r.notZero _),hz]
  let m := xs.length-1-j.val
  obtain ⟨wr,z,hrL,hrRun,hrF⟩ := select_bit_until r.reverseIndex r.copy
    (r.notZero _) (r.notZero _) (r.apart (by decide)) inp i v m hvZ hvR
      (by rw [hvL]; dsimp [m]; omega)
  have ha : v.length-1-m=j.val := by rw [hvL]; dsimp [m]; omega
  rw [ha,hvC] at hrRun
  let f := x.val.testBit j.val
  let ys := (Wide.bitPatch r.mask r.target f b).effect z |>.2
  have hzL : z.length=xs.length := hrRun.live.width.trans hvL
  have hzX : value (column r.target z)=x.val := by
    rw [hrF _ (r.apart (by decide)) (r.apart (by decide)),hvX]
  have hzM : value (column r.mask z)=2^j.val := by
    rw [hrF _ (r.apart (by decide)) (r.apart (by decide)),hvM]
  have hV := Wide.bitPatch_value r.mask r.target z x j b (by rwa [hzL]) hzX hzM
  have hFinal : Until (verifiedPatchDriver r b) inp verifiedPatchStop
      (Snapshot.relabel selectPC ⟨if f then 4 else 3,i,z⟩) [0] ⟨10,i,ys⟩ :=
    .more (select_not_exit _) (exit_write r b f inp i z) (.done rfl)
  have hRead := Until.graft selectPC (fun p _ => select_not_exit p)
    (select_patch_step r b inp) hrRun hFinal
  have hBridge : Until (verifiedPatchDriver r b) inp verifiedPatchStop
      (Snapshot.relabel maskPC ⟨4,i,u⟩) (0::(wr++[0])) ⟨10,i,ys⟩ :=
    .more (mask_not_exit _) (enter_read r b inp i u) hRead
  refine ⟨wm++0::(wr++[0]),ys,?_,?_,hV.1,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]
    dsimp [m] at hrL
    omega
  · exact Until.graft maskPC (fun p _ => mask_not_exit p)
      (mask_patch_step r b inp) hmRun hBridge
  · intro p h1 h2 h3 h4 h5
    exact (hV.2 p h5).trans ((hrF p h3 h4).trans (hvF p h1 h2 h4))

abbrev verifiedPatchSize := 11*Wide.size slots

def verifiedPatchCommand (r : PatchSlots) (b : Bool) : Source verifiedPatchSize 2 :=
  singleChoice (Wide.drive (verifiedPatchDriver r b)) 2

def verifiedPatchExit : Fin verifiedPatchSize → Bool := Wide.nodeExit verifiedPatchStop

def verifiedPatchStart {n : ℕ} (r : PatchSlots) (b : Bool) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config verifiedPatchSize n :=
  Wide.driveStart (verifiedPatchDriver r b) 0 i (2*(base+1)) t

def verifiedPatchDone {n : ℕ} (r : PatchSlots) (b : Bool) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config verifiedPatchSize n :=
  Wide.driveStart (verifiedPatchDriver r b) 10 i (2*(base+1)) t

/-- Fixed binary replay of the full read-modify-write. No guessed
old bit or preformed mask is given to the command. -/
theorem verified_patch_replay {n N base W k : ℕ} (r : PatchSlots) (b : Bool)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W)
    (x : Fin (2^k)) (j : Fin k) (hW : k≤W)
    (hi : value (column r.index B.rows)=j.val)
    (hr : value (column r.reverseIndex B.rows)=W-1-j.val)
    (hx : value (column r.target B.rows)=x.val) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤(2*W+6)*(4*(slots*W)+3) ∧
      FirstExit (verifiedPatchCommand r b) inp verifiedPatchExit
        (verifiedPatchStart r b i base B.tape) w (verifiedPatchDone r b i base V.tape) ∧
      BoundedTrace (verifiedPatchCommand r b) inp (2*(base+1+C*W))
        (verifiedPatchStart r b i base B.tape) w ∧
      value (column r.target V.rows)=(packedWrite x j b).val ∧
      (∀ p, p≠r.index → p≠r.mask → p≠r.reverseIndex → p≠r.copy → p≠r.target →
        column p V.rows=column p B.rows) := by
  obtain ⟨w,ws,hl,h,hvalue,hcols⟩ := verified_patch_until r b inp i B.rows x j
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
    · rw [hcols _ (r.notZero _) (r.notZero _) (r.notZero _) (r.notZero _) (r.notZero _),B.zeroed]
    · rw [hcols _ (r.notDim _) (r.notDim _) (r.notDim _) (r.notDim _) (r.notDim _),B.dimension]
  refine ⟨List.replicate v.length 0,V,?_,hret,hb,hvalue,hcols⟩
  rw [List.length_replicate]
  exact hcost.trans (Nat.mul_le_mul_right _ hl)

theorem verified_patch_first_return {n N base W k : ℕ} (r : PatchSlots) (b : Bool)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W)
    (x : Fin (2^k)) (j : Fin k) (hW : k≤W)
    (hi : value (column r.index B.rows)=j.val)
    (hr : value (column r.reverseIndex B.rows)=W-1-j.val)
    (hx : value (column r.target B.rows)=x.val)
    {w : List (Fin 2)} {p : Config verifiedPatchSize n}
    (h : FirstExit (verifiedPatchCommand r b) inp verifiedPatchExit
      (verifiedPatchStart r b i base B.tape) w p) :
    ∃ V : Bank N base W, p=verifiedPatchDone r b i base V.tape ∧
      value (column r.target V.rows)=(packedWrite x j b).val ∧
      (∀ p, p≠r.index → p≠r.mask → p≠r.reverseIndex → p≠r.copy → p≠r.target →
        column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,he,_,hv,hk⟩ := verified_patch_replay r b inp i B x j hW hi hr hx
  exact ⟨V,h.same_result (fun x a d => by simp [verifiedPatchCommand]) he,hv,hk⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
