import P11.TwoTrackRegisterMove

/-! Put a finite-control constant into a register without trusting
its old contents or reading a numeric oracle. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open Counter (value)
open Wide (Row column Until)

def constAddress (v : ℕ) (dst : Fin slots) : Wide.Driver slots (v+2) 1 where
  entry := ⟨0,by omega⟩
  cmd p := if p.val=0 then ⟨.copy,ev zero,dst,false⟩ else ⟨.add,ev zero,dst,true⟩
  branch p _ _ _ := if h : p.val+1<v+2 then .next ⟨p.val+1,h⟩ .stay else .next p .stay

def constAddressExit {v : ℕ} (p : Fin (v+2)) : Bool := decide (p.val=v+1)

private theorem const_aux {n v : ℕ} (dst : Fin slots) (hzD : ev zero≠dst)
    (inp : Fin n → Bool) (i : Fin (n+2)) (xs : List (Row slots))
    (p : Fin (v+2)) (hp : 0<p.val) (hz : value (column (ev zero) xs)=0)
    (hV : value (column dst xs)=p.val-1) (hFit : v<2^xs.length) :
    ∃ (w : List (Fin 1)) (ys : List (Row slots)), w.length≤v+1-p.val ∧
      Until (constAddress v dst) inp constAddressExit ⟨p,i,xs⟩ w ⟨⟨v+1,by omega⟩,i,ys⟩ ∧
      value (column dst ys)=v ∧ ∀ j, j≠dst → column j ys=column j xs := by
  generalize hD : v+1-p.val=d
  induction d generalizing p xs with
  | zero =>
    have hEq : p=⟨v+1,by omega⟩ := by
      apply Fin.ext
      change p.val=v+1
      have := p.isLt
      omega
    rw [hEq] at hV ⊢
    exact ⟨[],xs,by simp,.done (by simp [constAddressExit]),by simpa using hV,fun _ _ => rfl⟩
  | succ d ih =>
    let p' : Fin (v+2) := ⟨p.val+1,by have := p.isLt; omega⟩
    let Y := Wide.evaluate .add (ev zero) dst true xs
    have hp' : p.val+1<v+2 := p'.isLt
    have hyL : Y.2.length=xs.length := Wide.eval_length ..
    have hFrame (j : Fin slots) (hj : j≠dst) : column j Y.2=column j xs :=
      Wide.other_column _ _ _ _ _ _ hj
    have hJ : value (column dst Y.2)=p.val := by
      let j : Fin (2^xs.length) := ⟨p.val-1,by omega⟩
      let j' : Fin (2^xs.length) := ⟨p.val,by omega⟩
      have hm : move .right j=some j' := by
        have ht : j.val+1<2^xs.length := by change p.val-1+1<_; omega
        simp only [move,dif_pos ht,Option.some.injEq]
        apply Fin.ext
        change p.val-1+1=p.val
        omega
      simpa [Y,show Direction.right≠Direction.left from by decide] using
        address_arithmetic .right dst xs j j' hz hV le_rfl hm (by decide)
    have hZ : value (column (ev zero) Y.2)=0 := by rw [hFrame _ hzD,hz]
    have hCarry : value (column dst Y.2)=p'.val-1 := by simpa [p'] using hJ
    have hDec : v+1-p'.val=d := by change v+1-(p.val+1)=d; omega
    obtain ⟨w,ys,hl,he,hv,hF⟩ := ih Y.2 p' (by change 0<p.val+1; omega)
      hZ hCarry (by rwa [hyL]) hDec
    have hStep : Wide.nextLive (constAddress v dst) inp ⟨p,i,xs⟩ 0=some ⟨p',i,Y.2⟩ := by
      simp only [Wide.nextLive,constAddress,Wide.Command.effect,if_neg hp.ne',
        dif_pos hp',p',Y,move,Option.map_some]
      rfl
    have hNot : constAddressExit p=false := by
      simp [constAddressExit,show p.val≠v+1 by omega]
    exact ⟨0::w,ys,by simpa only [List.length_cons] using Nat.succ_le_succ hl,
      .more hNot hStep he,hv,fun j hj => (hF j hj).trans (hFrame j hj)⟩

theorem const_address_until {n : ℕ} (v : ℕ) (dst : Fin slots) (hzD : ev zero≠dst)
    (inp : Fin n → Bool) (i : Fin (n+2)) (xs : List (Row slots))
    (hz : value (column (ev zero) xs)=0) (hFit : v<2^xs.length) :
    ∃ (w : List (Fin 1)) (ys : List (Row slots)), w.length≤v+1 ∧
      Until (constAddress v dst) inp constAddressExit
        ⟨(constAddress v dst).entry,i,xs⟩ w ⟨⟨v+1,by omega⟩,i,ys⟩ ∧
      value (column dst ys)=v ∧ ∀ j, j≠dst → column j ys=column j xs := by
  let Y := Wide.evaluate .copy (ev zero) dst false xs
  let p : Fin (v+2) := ⟨1,by omega⟩
  have hF (j : Fin slots) (hj : j≠dst) : column j Y.2=column j xs :=
    Wide.other_column _ _ _ _ _ _ hj
  have hLen : Y.2.length=xs.length := Wide.eval_length ..
  have hZ : value (column (ev zero) Y.2)=0 := by rw [hF _ hzD,hz]
  have hY : value (column dst Y.2)=p.val-1 := by
    rw [show column dst Y.2=column (ev zero) xs from Wide.copy_destination _ _ _ _,hz]
    rfl
  obtain ⟨w,ys,hl,he,hV,hR⟩ := const_aux (v:=v) dst hzD inp i Y.2 p (by change 0<1; decide)
    hZ hY (by rwa [hLen])
  have hStep : Wide.nextLive (constAddress v dst) inp ⟨(constAddress v dst).entry,i,xs⟩ 0=
      some ⟨p,i,Y.2⟩ := by
    simp [Wide.nextLive,constAddress,Wide.Command.effect,p,Y,move,show 1<v+2 by omega]
  have hNot : constAddressExit (constAddress v dst).entry=false := by
    simp [constAddress,constAddressExit]
  refine ⟨0::w,ys,?_,.more hNot hStep he,hV,fun j hj => (hR j hj).trans (hF j hj)⟩
  change w.length+1≤v+1
  change w.length≤v+1-1 at hl
  omega

abbrev constantAddressSize (v : ℕ) := (v+2)*Wide.size slots

def constAddressCommand (v : ℕ) (dst : Fin slots) : Source (constantAddressSize v) 2 :=
  singleChoice (Wide.drive (constAddress v dst)) 2

def constAddressForm (v : ℕ) (dst : Fin slots) {n : ℕ} (p : Fin (v+2))
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config (constantAddressSize v) n :=
  Wide.driveStart (constAddress v dst) p i (2*(base+1)) t

theorem const_address_replay {n N base W : ℕ} (v : ℕ) (dst : Fin slots)
    (hz : ev zero≠dst) (hd : ev dim≠dst)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W) (hV : v<2^W) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤(v+1)*(4*(slots*W)+3) ∧
      FirstExit (constAddressCommand v dst) inp (Wide.nodeExit constAddressExit)
        (constAddressForm v dst (constAddress v dst).entry i base B.tape) w
        (constAddressForm v dst ⟨v+1,by omega⟩ i base V.tape) ∧
      BoundedTrace (constAddressCommand v dst) inp (2*(base+1+C*W))
        (constAddressForm v dst (constAddress v dst).entry i base B.tape) w ∧
      value (column dst V.rows)=v ∧ ∀ p, p≠dst → column p V.rows=column p B.rows := by
  obtain ⟨w,ys,hl,h,hValue,hFrame⟩ := const_address_until v dst hz inp i B.rows B.zeroed (by rwa [B.width])
  obtain ⟨xs,V,hV,hl',he,hb⟩ := bank_controller_replay B h (hFrame _ hz) (hFrame _ hd)
  exact ⟨xs,V,hl'.trans (Nat.mul_le_mul_right _ hl),he,hb,by rwa [hV],fun p hp => by rw [hV,hFrame p hp]⟩

theorem const_address_first_return {n N base W : ℕ} (v : ℕ) (dst : Fin slots)
    (hz : ev zero≠dst) (hd : ev dim≠dst)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W) (hV : v<2^W)
    {w : List (Fin 2)} {p : Config (constantAddressSize v) n}
    (h : FirstExit (constAddressCommand v dst) inp (Wide.nodeExit constAddressExit)
      (constAddressForm v dst (constAddress v dst).entry i base B.tape) w p) :
    ∃ V : Bank N base W, p=constAddressForm v dst ⟨v+1,by omega⟩ i base V.tape ∧
      value (column dst V.rows)=v ∧ ∀ j, j≠dst → column j V.rows=column j B.rows := by
  obtain ⟨_,V,_,he,_,hv,hf⟩ := const_address_replay v dst hz hd inp i B hV
  exact ⟨V,h.same_result (fun _ _ _ => by simp [constAddressCommand]) he,hv,hf⟩

def copyAddress (src dst : Fin slots) : Wide.Driver slots 2 1 where
  entry := 0
  cmd _ := ⟨.copy,src,dst,false⟩
  branch _ _ _ _ := .next 1 .stay

def copyAddressExit (p : Fin 2) : Bool := p==1

def copyAddressCommand (src dst : Fin slots) : Source (2*Wide.size slots) 2 :=
  singleChoice (Wide.drive (copyAddress src dst)) 2

def copyAddressForm {n : ℕ} (src dst : Fin slots) (p : Fin 2)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config (2*Wide.size slots) n :=
  Wide.driveStart (copyAddress src dst) p i (2*(base+1)) t

/-- Duplicate the old work address before the packed write uses it as
a destructive counter. The subsequent head move can use the other copy. -/
theorem copy_address_replay {n N base W : ℕ} (src dst : Fin slots)
    (hz : ev zero≠dst) (hd : ev dim≠dst) (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N base W) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤4*(slots*W)+3 ∧
      FirstExit (copyAddressCommand src dst) inp (Wide.nodeExit copyAddressExit)
        (copyAddressForm src dst 0 i base B.tape) w (copyAddressForm src dst 1 i base V.tape) ∧
      BoundedTrace (copyAddressCommand src dst) inp (2*(base+1+C*W))
        (copyAddressForm src dst 0 i base B.tape) w ∧
      column dst V.rows=column src B.rows ∧ ∀ p, p≠dst → column p V.rows=column p B.rows := by
  let ys := (Wide.evaluate .copy src dst false B.rows).2
  have he : Wide.nextLive (copyAddress src dst) inp ⟨0,i,B.rows⟩ 0=some ⟨1,i,ys⟩ := rfl
  have h : Until (copyAddress src dst) inp copyAddressExit ⟨0,i,B.rows⟩ [0] ⟨1,i,ys⟩ :=
    .more rfl he (.done rfl)
  have hf (p : Fin slots) (hp : p≠dst) : column p ys=column p B.rows :=
    Wide.other_column _ _ _ _ _ _ hp
  obtain ⟨xs,V,hV,hl,hex,hb⟩ := bank_controller_replay B h (hf _ hz) (hf _ hd)
  refine ⟨xs,V,?_,hex,hb,?_,fun p hp => by rw [hV,hf p hp]⟩
  · simpa using hl
  · rw [hV]; exact Wide.copy_destination _ _ _ _

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
