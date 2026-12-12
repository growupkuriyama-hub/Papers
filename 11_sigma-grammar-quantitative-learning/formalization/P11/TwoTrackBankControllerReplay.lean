import P11.TwoTrackPackedReadCommand

/-! Common replay wrapper for prepared banks in the odd physical
lane. A bounded register run preserving the two header columns
has a first exit on the actual binary program. Input head moves
are allowed, but the output head is the one proved by the driver. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (column)

theorem bank_controller_replay {K n N base W : ℕ}
    {D : Wide.Driver slots K 1} {stop : Fin K → Bool} {inp : Fin n → Bool}
    {src dst : Fin K} {i j : Fin (n+2)} (B : Bank N base W)
    {w : List (Fin 1)} {ws : List (Wide.Row slots)}
    (h : Wide.Until D inp stop ⟨src,i,B.rows⟩ w ⟨dst,j,ws⟩)
    (hzero : column (ev zero) ws=column (ev zero) B.rows)
    (hdim : column (ev dim) ws=column (ev dim) B.rows) :
    ∃ (as : List (Fin 2)) (V : Bank N base W),
      V.rows=ws ∧ as.length≤w.length*(4*(slots*W)+3) ∧
      FirstExit (singleChoice (Wide.drive D) 2) inp (Wide.nodeExit stop)
        (Wide.driveStart D src i (2*(base+1)) B.tape) as
        (Wide.driveStart D dst j (2*(base+1)) V.tape) ∧
      BoundedTrace (singleChoice (Wide.drive D) 2) inp (2*(base+1+C*W))
        (Wide.driveStart D src i (2*(base+1)) B.tape) as := by
  have hpos : 2*base+1+1=2*(base+1) := by omega
  have hend (U : ℕ) : 2*base+1+1+slots*U=2*(base+1+C*U) := by
    change 2*base+1+1+(2*C)*U=2*(base+1+C*U)
    ring
  obtain ⟨v,t,hcost,hs,hf,hrows,hframe⟩ := h.replay (2*base+1) B.tape B.leftPartner
    (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  rw [B.width] at hcost hframe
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
    · rw [hzero,B.zeroed]
    · rw [hdim,B.dimension]
  exact ⟨List.replicate v.length 0,V,rfl,by rwa [List.length_replicate],hret,hb⟩

abbrev packedReadSize := 8*Wide.size slots

def packedReadCommand (r : AddressedPatch) : Source packedReadSize 2 :=
  singleChoice (Wide.drive (packedReadDriver r)) 2

def packedReadExit : Fin packedReadSize → Bool := Wide.nodeExit packedReadStop

def packedReadStart {n : ℕ} (r : AddressedPatch) (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) :
    Config packedReadSize n :=
  Wide.driveStart (packedReadDriver r) 0 i (2*(base+1)) t

def packedReadDone {n : ℕ} (r : AddressedPatch) (bit : Bool) (i : Fin (n+2)) (base : ℕ)
    (t : ℕ → Symbol) : Config packedReadSize n :=
  Wide.driveStart (packedReadDriver r) (if bit then 7 else 6) i (2*(base+1)) t

/-- The physical command reads the actual work bit. It does not
write into the source tape register, and its addressed input head
remains available to the caller. -/
theorem packed_read_replay {n N base W : ℕ} (r : AddressedPatch) (inp : Fin n → Bool)
    (i : Fin (n+2)) (B : Bank N base W) (j : ℕ) (hj : j<W)
    (hi : value (column r.patch.index B.rows)=j)
    (hr : value (column r.width B.rows)=W-1) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤(2*(W-j)+3)*(4*(slots*W)+3) ∧
      FirstExit (packedReadCommand r) inp packedReadExit (packedReadStart r i base B.tape) w
        (packedReadDone r ((value (column r.patch.target B.rows)).testBit j) i base V.tape) ∧
      BoundedTrace (packedReadCommand r) inp (2*(base+1+C*W)) (packedReadStart r i base B.tape) w ∧
      ∀ p, p≠r.patch.reverseIndex → p≠r.patch.copy → column p V.rows=column p B.rows := by
  obtain ⟨w,ws,hl,h,hf⟩ := packed_read_until r inp i B.rows j (by rwa [B.width])
    B.zeroed hi (by rwa [B.width])
  obtain ⟨as,V,hV,hcost,hret,hb⟩ := bank_controller_replay B h
    (hf _ (r.patch.notZero _) (r.patch.notZero _)) (hf _ (r.patch.notDim _) (r.patch.notDim _))
  rw [B.width] at hl
  exact ⟨as,V,hcost.trans (Nat.mul_le_mul_right _ hl),hret,hb,
    fun p hp hq => by rw [hV,hf p hp hq]⟩

theorem packed_read_first_return {n N base W : ℕ} (r : AddressedPatch) (inp : Fin n → Bool)
    (i : Fin (n+2)) (B : Bank N base W) (j : ℕ) (hj : j<W)
    (hi : value (column r.patch.index B.rows)=j)
    (hr : value (column r.width B.rows)=W-1)
    {w : List (Fin 2)} {p : Config packedReadSize n}
    (h : FirstExit (packedReadCommand r) inp packedReadExit (packedReadStart r i base B.tape) w p) :
    ∃ V : Bank N base W,
      p=packedReadDone r ((value (column r.patch.target B.rows)).testBit j) i base V.tape ∧
      ∀ c, c≠r.patch.reverseIndex → c≠r.patch.copy → column c V.rows=column c B.rows := by
  obtain ⟨_,V,_,ht,_,hf⟩ := packed_read_replay r inp i B j hj hi hr
  exact ⟨V,h.same_result (fun _ _ _ => by simp [packedReadCommand]) ht,hf⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
