import P11.TwoTrackBankControllerReplay

/-! Dispatch a bounded, constant-size control table from a numeric
register. The decoder reaches one of q valid result states or the
explicit invalid state after at most q physical countdown sweeps. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (Row column Snapshot Until)

abbrev ordinalDecoderNodes (q : ℕ) := q+(q+1)

def decodedOrdinal (q v : ℕ) : Fin (q+1) := ⟨min v q,by omega⟩

def ordinalDecoder (q : ℕ) (hq : 0<q) (counter : Fin slots) :
    Wide.Driver slots (ordinalDecoderNodes q) 1 where
  entry := leftPC ⟨0,hq⟩
  cmd _ := shiftDec counter
  branch node f _ _ :=
    match (finSumFinEquiv (m:=q) (n:=q+1)).symm node with
    | .inl p =>
      if f then .next (rightPC (decodedOrdinal q p.val)) .stay
      else if h : p.val+1<q then .next (leftPC ⟨p.val+1,h⟩) .stay
      else .next (rightPC (decodedOrdinal q q)) .stay
    | .inr p => .next (rightPC p) .stay

def ordinalDecoderStop {q : ℕ} (p : Fin (ordinalDecoderNodes q)) : Bool :=
  match (finSumFinEquiv (m:=q) (n:=q+1)).symm p with
  | .inl _ => false
  | .inr _ => true

private theorem ordinal_left_not_exit {q : ℕ} (p : Fin q) :
    ordinalDecoderStop (leftPC p)=false := by simp [ordinalDecoderStop,leftPC]

private theorem ordinal_right_exits {q : ℕ} (p : Fin (q+1)) :
    ordinalDecoderStop (rightPC p)=true := by simp [ordinalDecoderStop,rightPC]

private theorem decode_aux {n q : ℕ} (hq : 0<q) (counter : Fin slots)
    (hzC : ev zero≠counter) (inp : Fin n → Bool) (i : Fin (n+2))
    (p : Fin q) (v : ℕ) (xs : List (Row slots))
    (hz : value (column (ev zero) xs)=0) (hV : value (column counter xs)=v) :
    ∃ w ys, w.length≤q-p.val ∧
      Until (ordinalDecoder q hq counter) inp ordinalDecoderStop ⟨leftPC p,i,xs⟩ w
        ⟨rightPC (decodedOrdinal q (p.val+v)),i,ys⟩ ∧
      ∀ c, c≠counter → column c ys=column c xs := by
  induction v generalizing p xs with
  | zero =>
    let ys := ((shiftDec counter).effect xs).2
    have hf : ((shiftDec counter).effect xs).1=true :=
      (Wide.bank_borrow_iff (ev zero) counter xs hz).mpr hV
    have hStep : Wide.nextLive (ordinalDecoder q hq counter) inp ⟨leftPC p,i,xs⟩ 0=
        some ⟨rightPC (decodedOrdinal q (p.val+0)),i,ys⟩ := by
      simp [Wide.nextLive,ordinalDecoder,leftPC,hf,ys,move]
    exact ⟨[0],ys,by simp; have := p.isLt; omega,
      .more (ordinal_left_not_exit p) hStep (.done (ordinal_right_exits _)),
      fun c hc => Wide.other_column _ _ _ _ _ _ hc⟩
  | succ v ih =>
    let ys := ((shiftDec counter).effect xs).2
    have hf : ((shiftDec counter).effect xs).1=false := by
      cases hf : ((shiftDec counter).effect xs).1
      · rfl
      · have he := (Wide.bank_borrow_iff (ev zero) counter xs hz).mp hf
        omega
    have hh := Wide.subtract_value (ev zero) counter true xs
    change value (column counter ys)+value (column (ev zero) xs)+Register.bit true =
      value (column counter xs)+2^xs.length*Register.bit ((shiftDec counter).effect xs).1 at hh
    have hy : value (column counter ys)=v := by
      simp only [hf,hz,hV,Register.bit,if_true,Bool.false_eq_true,if_false,Nat.mul_zero,
        Nat.add_zero] at hh
      omega
    have hframe (c : Fin slots) (hc : c≠counter) : column c ys=column c xs :=
      Wide.other_column _ _ _ _ _ _ hc
    by_cases hNext : p.val+1<q
    · let next : Fin q := ⟨p.val+1,hNext⟩
      obtain ⟨w,z,hl,ht,hkeep⟩ := ih next ys (by rw [hframe _ hzC,hz]) hy
      have hs : Wide.nextLive (ordinalDecoder q hq counter) inp ⟨leftPC p,i,xs⟩ 0=
          some ⟨leftPC next,i,ys⟩ := by
        simp [Wide.nextLive,ordinalDecoder,leftPC,hf,ys,move,hNext,next]
      have he : next.val+v=p.val+(v+1) := by dsimp [next]; omega
      rw [he] at ht
      refine ⟨0::w,z,?_,.more (ordinal_left_not_exit p) hs ht,?_⟩
      · simp only [List.length_cons]
        change w.length≤q-(p.val+1) at hl
        omega
      · intro c hc
        exact (hkeep c hc).trans (hframe c hc)
    · have hs : Wide.nextLive (ordinalDecoder q hq counter) inp ⟨leftPC p,i,xs⟩ 0=
          some ⟨rightPC (decodedOrdinal q q),i,ys⟩ := by
        simp [Wide.nextLive,ordinalDecoder,leftPC,hf,ys,move,hNext]
      have he : decodedOrdinal q q=decodedOrdinal q (p.val+(v+1)) := by
        apply Fin.ext
        change min q q=min (p.val+(v+1)) q
        rw [Nat.min_self,Nat.min_eq_right (by omega)]
      rw [he] at hs
      exact ⟨[0],ys,by simp; have := p.isLt; omega,
        .more (ordinal_left_not_exit p) hs (.done (ordinal_right_exits _)),hframe⟩

theorem ordinal_decoder_until {n q : ℕ} (hq : 0<q) (counter : Fin slots)
    (hzC : ev zero≠counter) (inp : Fin n → Bool) (i : Fin (n+2))
    (xs : List (Row slots)) (hz : value (column (ev zero) xs)=0) :
    ∃ w ys, w.length≤q ∧
      Until (ordinalDecoder q hq counter) inp ordinalDecoderStop
        ⟨(ordinalDecoder q hq counter).entry,i,xs⟩ w
        ⟨rightPC (decodedOrdinal q (value (column counter xs))),i,ys⟩ ∧
      ∀ c, c≠counter → column c ys=column c xs := by
  simpa only [ordinalDecoder,Nat.sub_zero,Nat.zero_add] using decode_aux hq counter hzC inp i
    ⟨0,hq⟩ (value (column counter xs)) xs hz rfl

@[simp] theorem decoded_is_valid {q v : ℕ} : (decodedOrdinal q v).val<q ↔ v<q := by
  change min v q<q ↔ v<q
  constructor
  · intro h
    by_contra! hn
    rw [Nat.min_eq_right hn] at h
    exact (Nat.lt_irrefl _ h).elim
  · intro h
    rwa [Nat.min_eq_left h.le]

abbrev ordinalDecoderSize (q : ℕ) := ordinalDecoderNodes q*Wide.size slots

def ordinalDecoderCommand (q : ℕ) (hq : 0<q) (counter : Fin slots) :
    Source (ordinalDecoderSize q) 2 :=
  singleChoice (Wide.drive (ordinalDecoder q hq counter)) 2

def ordinalPhysicalExit {q : ℕ} : Fin (ordinalDecoderSize q) → Bool :=
  Wide.nodeExit ordinalDecoderStop

def ordinalDecoderStart {n q : ℕ} (hq : 0<q) (counter : Fin slots) (i : Fin (n+2))
    (base : ℕ) (t : ℕ → Symbol) : Config (ordinalDecoderSize q) n :=
  Wide.driveStart (ordinalDecoder q hq counter) (leftPC ⟨0,hq⟩) i (2*(base+1)) t

def ordinalDecoderDone {n q : ℕ} (hq : 0<q) (counter : Fin slots) (v : ℕ)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config (ordinalDecoderSize q) n :=
  Wide.driveStart (ordinalDecoder q hq counter) (rightPC (decodedOrdinal q v)) i (2*(base+1)) t

theorem ordinal_decoder_replay {n N base W q : ℕ} (hq : 0<q) (counter : Fin slots)
    (hzC : ev zero≠counter) (hnC : ev dim≠counter)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤q*(4*(slots*W)+3) ∧
      FirstExit (ordinalDecoderCommand q hq counter) inp ordinalPhysicalExit
        (ordinalDecoderStart hq counter i base B.tape) w
        (ordinalDecoderDone hq counter (value (column counter B.rows)) i base V.tape) ∧
      BoundedTrace (ordinalDecoderCommand q hq counter) inp (2*(base+1+C*W))
        (ordinalDecoderStart hq counter i base B.tape) w ∧
      ∀ p, p≠counter → column p V.rows=column p B.rows := by
  obtain ⟨w,ws,hl,h,hf⟩ := ordinal_decoder_until hq counter hzC inp i B.rows B.zeroed
  obtain ⟨as,V,he,hc,hret,hb⟩ := bank_controller_replay B h (hf _ hzC) (hf _ hnC)
  exact ⟨as,V,hc.trans (Nat.mul_le_mul_right _ hl),hret,hb,fun p hp => by rw [he,hf p hp]⟩

theorem ordinal_decoder_first_return {n N base W q : ℕ} (hq : 0<q) (counter : Fin slots)
    (hzC : ev zero≠counter) (hnC : ev dim≠counter)
    (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N base W)
    {w : List (Fin 2)} {p : Config (ordinalDecoderSize q) n}
    (h : FirstExit (ordinalDecoderCommand q hq counter) inp ordinalPhysicalExit
      (ordinalDecoderStart hq counter i base B.tape) w p) :
    ∃ V : Bank N base W,
      p=ordinalDecoderDone hq counter (value (column counter B.rows)) i base V.tape ∧
      ∀ c, c≠counter → column c V.rows=column c B.rows := by
  obtain ⟨_,V,_,hret,_,hF⟩ := ordinal_decoder_replay hq counter hzC hnC inp i B
  exact ⟨V,h.same_result (fun _ _ _ => by simp [ordinalDecoderCommand]) hret,hF⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
