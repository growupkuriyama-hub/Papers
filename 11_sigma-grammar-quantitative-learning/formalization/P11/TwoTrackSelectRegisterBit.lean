import P11.TwoTrackRegisterShift

/-! Select an indexed bit of a packed work word on a literal bank.
A caller supplies W-1-j in the counter (W is the row count).
A bounded shift loop selects bit j without directly addressing a
work cell; no other live columns are used. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

def shiftDec (ctr : Fin slots) : Wide.Command slots := ⟨.subtract,ev zero,ctr,true⟩

private theorem shift_decrement {ctr : Fin slots} (xs : List (Row slots))
    (hz : value (column (ev zero) xs)=0) (hcnt : 0<value (column ctr xs)) :
    ((shiftDec ctr).effect xs).1=false ∧
      value (column ctr ((shiftDec ctr).effect xs).2)+1=value (column ctr xs) := by
  have he := Wide.bank_borrow_iff (ev zero) ctr xs hz
  have hf : ((shiftDec ctr).effect xs).1=false := by
    have hn : ((shiftDec ctr).effect xs).1≠true := fun h => by have hh := he.mp h; omega
    simpa using hn
  have h := Wide.subtract_value (ev zero) ctr true xs
  have h' : (Wide.evaluate .subtract (ev zero) ctr true xs).1=false := hf
  rw [hz,h'] at h
  exact ⟨hf,by simpa [shiftDec,Wide.Command.effect,Register.bit] using h⟩

def selectBitDriver (ctr dst : Fin slots) : Wide.Driver slots 5 1 where
  entry := 0
  cmd p := if p=0 then shiftDec ctr else shiftLeft dst
  branch p f _ _ :=
    if p=0 then .next (if f then 2 else 1) .stay
    else if p=1 then .next 0 .stay
    else .next (if f then 4 else 3) .stay

def selectBitStop (p : Fin 5) : Bool := p==3 || p==4

private theorem select_bit_until {n : ℕ} (ctr dst : Fin slots)
    (hzc : ev zero≠ctr) (hzd : ev zero≠dst) (hcd : ctr≠dst)
    (inp : Fin n → Bool) (i : Fin (n+2)) (xs : List (Row slots)) (m : ℕ)
    (hz : value (column (ev zero) xs)=0) (hm : value (column ctr xs)=m)
    (hfit : m<xs.length) :
    ∃ w ys,
      w.length≤2*m+2 ∧
      Wide.Until (selectBitDriver ctr dst) inp selectBitStop ⟨0,i,xs⟩ w
        ⟨if (value (column dst xs)).testBit (xs.length-1-m) then 4 else 3,i,ys⟩ ∧
      (∀ p, p≠ctr → p≠dst → column p ys=column p xs) := by
  induction m generalizing xs with
  | zero =>
    let ys := ((shiftDec ctr).effect xs).2
    let f := (value (column dst xs)).testBit (xs.length-1)
    have hdec : ((shiftDec ctr).effect xs).1=true :=
      (Wide.bank_borrow_iff (ev zero) ctr xs hz).mpr hm
    have hlen : ys.length=xs.length := Wide.eval_length ..
    have hdst : column dst ys=column dst xs := Wide.other_column _ _ _ _ _ _ hcd.symm
    have hf : ((shiftLeft dst).effect ys).1=f := by
      rw [shift_out_bit _ _ (by rw [hlen]; omega),hlen,hdst]
    have h₀ : Wide.nextLive (selectBitDriver ctr dst) inp ⟨0,i,xs⟩ 0=some ⟨2,i,ys⟩ := by
      simp [Wide.nextLive,selectBitDriver,hdec,ys,move]
    have h₁ : Wide.nextLive (selectBitDriver ctr dst) inp ⟨2,i,ys⟩ 0=
        some ⟨if f then 4 else 3,i,((shiftLeft dst).effect ys).2⟩ := by
      simp [Wide.nextLive,selectBitDriver,show (2 : Fin 5)≠0 by decide,
        show (2 : Fin 5)≠1 by decide,hf,move]
    have hstop : selectBitStop (if f then 4 else 3)=true := by cases f <;> decide
    refine ⟨[0,0],((shiftLeft dst).effect ys).2,by simp,?_,?_⟩
    · simpa only [Nat.sub_zero,f] using
        (show Wide.Until (selectBitDriver ctr dst) inp selectBitStop ⟨0,i,xs⟩ [0,0]
          ⟨if f then 4 else 3,i,((shiftLeft dst).effect ys).2⟩ from
            .more rfl h₀ (.more rfl h₁ (.done hstop)))
    · intro p h1 h2
      exact (Wide.other_column _ _ _ _ _ _ h2).trans (Wide.other_column _ _ _ _ _ _ h1)
  | succ m ih =>
    let ys := ((shiftDec ctr).effect xs).2
    let zs := ((shiftLeft dst).effect ys).2
    have hd := shift_decrement (ctr:=ctr) xs hz (by omega)
    have hy : value (column ctr ys)=m := by change value (column ctr ((shiftDec ctr).effect xs).2)=m; omega
    have hzctr : value (column ctr zs)=m :=
      (congrArg value (Wide.other_column _ _ _ _ _ _ hcd)).trans hy
    have hlen₁ : ys.length=xs.length := Wide.eval_length ..
    have hlen₂ : zs.length=xs.length := (Wide.eval_length ..).trans hlen₁
    have hframe (p : Fin slots) (h1 : p≠ctr) (h2 : p≠dst) : column p zs=column p xs :=
      (Wide.other_column _ _ _ _ _ _ h2).trans (Wide.other_column _ _ _ _ _ _ h1)
    have hzero : value (column (ev zero) zs)=0 := (congrArg value (hframe _ hzc hzd)).trans hz
    obtain ⟨w,V,hl,hu,hkeep⟩ := ih zs hzero hzctr (by rw [hlen₂]; omega)
    have h₀ : Wide.nextLive (selectBitDriver ctr dst) inp ⟨0,i,xs⟩ 0=some ⟨1,i,ys⟩ := by
      simp [Wide.nextLive,selectBitDriver,hd.1,ys,move]
    have h₁ : Wide.nextLive (selectBitDriver ctr dst) inp ⟨1,i,ys⟩ 0=some ⟨0,i,zs⟩ := by
      simp [Wide.nextLive,selectBitDriver,show (1 : Fin 5)≠0 by decide,zs,move]
    have hydata : column dst ys=column dst xs := Wide.other_column _ _ _ _ _ _ hcd.symm
    have hzdata : value (column dst zs)=2*value (column dst xs)%2^xs.length := by
      change value (column dst ((shiftLeft dst).effect ys).2)=_
      rw [(shift_value dst ys).1,hlen₁,hydata]
    have hb : (value (column dst zs)).testBit (zs.length-1-m)=
        (value (column dst xs)).testBit (xs.length-1-(m+1)) := by
      rw [hzdata,hlen₂,Nat.testBit_mod_two_pow,show (2:ℕ)=2^1 from rfl,Nat.testBit_two_pow_mul]
      simp [show xs.length-1-m<xs.length by omega,show 1≤xs.length-1-m by omega,
        show xs.length-1-m-1=xs.length-1-(m+1) by omega]
    rw [hb] at hu
    exact ⟨0::0::w,V,by simp; omega,.more rfl h₀ (.more rfl h₁ hu),
      fun p h1 h2 => (hkeep p h1 h2).trans (hframe p h1 h2)⟩

abbrev selectBitSize := 5*Wide.size slots
def selectBitCommand (ctr dst : Fin slots) : Source selectBitSize 2 :=
  singleChoice (Wide.drive (selectBitDriver ctr dst)) 2
def selectBitExit : Fin selectBitSize → Bool := Wide.nodeExit selectBitStop

def selectBitStart {n : ℕ} (ctr dst : Fin slots) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config selectBitSize n := Wide.driveStart (selectBitDriver ctr dst) 0 i (2*(b+1)) t
def selectBitDone {n : ℕ} (ctr dst : Fin slots) (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config selectBitSize n := Wide.driveStart (selectBitDriver ctr dst) (if f then 4 else 3) i (2*(b+1)) t

/-- A literal physical command returns the selected bit, preserving
every register except the two scratch columns. -/
theorem select_bit_replay {n N b W : ℕ} (ctr dst : Fin slots)
    (hzc : ev zero≠ctr) (hzd : ev zero≠dst) (hNc : ev dim≠ctr) (hNd : ev dim≠dst) (hcd : ctr≠dst)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W) (j : ℕ) (hj : j<W)
    (hc : value (column ctr B.rows)=W-1-j) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤(2*(W-j))*(4*(slots*W)+3) ∧
      FirstExit (selectBitCommand ctr dst) inp selectBitExit (selectBitStart ctr dst i b B.tape) w
        (selectBitDone ctr dst ((value (column dst B.rows)).testBit j) i b V.tape) ∧
      BoundedTrace (selectBitCommand ctr dst) inp (2*(b+1+C*W)) (selectBitStart ctr dst i b B.tape) w ∧
      (∀ p, p≠ctr → p≠dst → column p V.rows=column p B.rows) := by
  let m := W-1-j
  have hm : m<B.rows.length := by rw [B.width]; dsimp [m]; omega
  obtain ⟨w,ws,hl,h,hcols⟩ := select_bit_until ctr dst hzc hzd hcd inp i B.rows m B.zeroed hc hm
  have hpos : 2*b+1+1=2*(b+1) := by omega
  have hend (U : ℕ) : 2*b+1+1+slots*U=2*(b+1+C*U) := by
    change 2*b+1+1+(2*C)*U=2*(b+1+C*U)
    ring
  obtain ⟨v,t,hcost,hs,hf,hrows,hframe⟩ := h.replay (2*b+1) B.tape B.leftPartner
    (by rw [hpos]; exact B.layout) (by rw [hend]; exact B.right)
  rw [B.width] at hcost hframe
  rw [hpos] at hrows hf hs
  have hBit : B.rows.length-1-m=j := by rw [B.width]; dsimp [m]; omega
  rw [hBit] at hf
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
    · rw [hcols _ hzc hzd,B.zeroed]
    · rw [hcols _ hNc hNd,B.dimension]
  refine ⟨List.replicate v.length 0,V,?_,hret,hb,hcols⟩
  rw [List.length_replicate]
  refine hcost.trans (Nat.mul_le_mul_right _ ?_)
  dsimp [m] at hl
  omega

theorem select_bit_first_return {n N b W : ℕ} (ctr dst : Fin slots)
    (hzc : ev zero≠ctr) (hzd : ev zero≠dst) (hNc : ev dim≠ctr) (hNd : ev dim≠dst) (hcd : ctr≠dst)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W) (j : ℕ) (hj : j<W)
    (hc : value (column ctr B.rows)=W-1-j)
    {w : List (Fin 2)} {p : Config selectBitSize n}
    (h : FirstExit (selectBitCommand ctr dst) inp selectBitExit (selectBitStart ctr dst i b B.tape) w p) :
    ∃ V : Bank N b W, p=selectBitDone ctr dst ((value (column dst B.rows)).testBit j) i b V.tape ∧
      (∀ p, p≠ctr → p≠dst → column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,he,_,hk⟩ := select_bit_replay ctr dst hzc hzd hNc hNd hcd inp i B j hj hc
  exact ⟨V,h.same_result (fun x a d => by simp [selectBitCommand]) he,hk⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
