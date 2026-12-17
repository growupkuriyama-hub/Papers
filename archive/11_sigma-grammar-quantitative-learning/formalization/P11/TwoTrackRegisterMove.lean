import P11.TwoTrackBankControllerReplay
import P11.TwoTrackSurveyArithmetic

/-! Update an encoded head position, with a real comparison against
its two endpoints. A rejected move never wraps the register. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open Counter (value)
open Wide (Row column Until)

def advanceAddress (d : Direction) (limit idx : Fin slots) : Wide.Driver slots 4 1 where
  entry := 0
  cmd p := if p=0 then
      ⟨.compare,(if d=.right then limit else ev zero),idx,false⟩
    else ⟨(if d=.left then .subtract else .add),ev zero,idx,true⟩
  branch p f _ _ :=
    .next (if p=0 then
        if d=.stay then 2 else if f then 1 else 3
      else 2) .stay

def addressMoveExit (p : Fin 4) : Bool := p==2 || p==3

private theorem compare_field (src idx : Fin slots) (xs : List (Row slots)) (p : Fin slots) :
    column p (Wide.evaluate .compare src idx false xs).2=column p xs := by
  by_cases h : p=idx
  · subst p
    rw [Wide.eval_destination,Register.compare_preserves,Wide.right_pair]
  · exact Wide.other_column _ _ _ _ _ _ h

private theorem compare_values (src idx : Fin slots) (xs : List (Row slots)) :
    (Wide.evaluate .compare src idx false xs).1=false ↔ value (column src xs)=value (column idx xs) := by
  simp only [Wide.compare_flag, true_and]
  exact ⟨congrArg value,value_eq_word _ _ (by simp [column])⟩

/-- After the positive guard, a unit step cannot overflow. Proof uses
the exact borrow/carry identities for the physical ALU. -/
theorem address_arithmetic {k : ℕ} (d : Direction) (idx : Fin slots)
    (xs : List (Row slots)) (j j' : Fin k)
    (hZero : value (column (ev zero) xs)=0) (hJ : value (column idx xs)=j.val)
    (hK : k≤2^xs.length) (hm : move d j=some j') (hD : d≠.stay) :
    value (column idx (Wide.evaluate (if d=.left then .subtract else .add)
      (ev zero) idx true xs).2)=j'.val := by
  cases d with
  | stay => exact (hD rfl).elim
  | left =>
    by_cases hj : j.val=0
    · simp [move,hj] at hm
    have hV : j'.val=j.val-1 := by
      simpa [move,hj] using congrArg (Option.map Fin.val) hm.symm
    let X := Wide.evaluate .subtract (ev zero) idx true xs
    have h : value (column idx X.2)+1=j.val+2^xs.length*Register.bit X.1 := by
      have h := Wide.subtract_value (ev zero) idx true xs
      rw [hZero,hJ] at h
      simpa [X,Register.bit] using h
    have hB := (Wide.bank_borrow_iff (ev zero) idx xs hZero).not.mpr (by omega : ¬value (column idx xs)=0)
    have hF : X.1=false := Bool.eq_false_iff.mpr hB
    rw [hF] at h
    simp [Register.bit] at h
    simp only [if_true]; change value (column idx X.2)=j'.val
    omega
  | right =>
    by_cases hj : j.val+1<k
    · have hV : j'.val=j.val+1 := by
        simpa [move,hj] using congrArg (Option.map Fin.val) hm.symm
      let X := Wide.evaluate .add (ev zero) idx true xs
      have h : value (column idx X.2)+2^xs.length*Register.bit X.1=j.val+1 := by
        have h := Wide.add_value (ev zero) idx true xs
        rw [hZero,hJ] at h
        simpa [X,Register.bit] using h
      have hb : j.val+1<2^xs.length := lt_of_lt_of_le hj hK
      have hF : X.1=false := by
        cases hi : X.1
        · rfl
        · rw [hi] at h
          simp [Register.bit] at h
          omega
      rw [hF] at h
      simpa [h,Register.bit,hV,show Direction.right≠Direction.left from by decide] using h
    · simp [move,hj] at hm

/-- The checked update returns 2 for a successful move and 3
for a forbidden move; every forbidden move preserves the position. -/
theorem address_move_until {k n : ℕ} (d : Direction) (limit idx : Fin slots)
    (inp : Fin n → Bool) (i : Fin (n+2)) (j : Fin k) (xs : List (Row slots))
    (hz : value (column (ev zero) xs)=0) (hj : value (column idx xs)=j.val)
    (hk : value (column limit xs)=k-1) :
    ∃ w ys, w.length≤2 ∧
      Until (advanceAddress d limit idx) inp addressMoveExit ⟨0,i,xs⟩ w
        ⟨if (move d j).isSome then 2 else 3,i,ys⟩ ∧
      value (column idx ys)=((move d j).map Fin.val).getD j.val ∧
      ∀ p, p≠idx → column p ys=column p xs := by
  have z0 : addressMoveExit (0 : Fin 4)=false := rfl
  have z1 : addressMoveExit (1 : Fin 4)=false := rfl
  have z2 : addressMoveExit (2 : Fin 4)=true := rfl
  have z3 : addressMoveExit (3 : Fin 4)=true := rfl
  let src := if d=.right then limit else ev zero
  let X := Wide.evaluate .compare src idx false xs
  have hX (p : Fin slots) : column p X.2=column p xs := compare_field src idx xs p
  have hF : X.1=false ↔ value (column src xs)=j.val := by rw [compare_values,hj]
  have hNext (a : Fin 4) :
      (if d=.stay then 2 else if X.1 then 1 else 3 : Fin 4)=a →
      Wide.nextLive (advanceAddress d limit idx) inp ⟨0,i,xs⟩ 0=
        some ⟨a,i,X.2⟩ := by
    intro ha
    simp [Wide.nextLive,advanceAddress,Wide.Command.effect,src,←ha,X,move]
  by_cases hD : d=.stay
  · subst d
    refine ⟨[0],X.2,by decide,?_,?_,fun p _ => hX p⟩
    · exact .more z0 (hNext 2 (by simp)) (.done z2)
    · rw [hX,hj]; rfl
  have hValid : X.1=true ↔ (move d j).isSome=true := by
    have hjlt := j.isLt
    cases d with
    | stay => contradiction
    | left =>
      have hf := hF
      simp [src,hz] at hf
      by_cases h : j.val=0
      · simp [move,h,hf.mpr h.symm]
      · have h' : X.1=true := by
          cases hx : X.1
          · exact (h (hf.mp hx).symm).elim
          · rfl
        simp [move,h,h']
    | right =>
      have hf := hF
      simp [src,hk] at hf
      by_cases h : j.val+1<k
      · have h' : X.1=true := by
          cases hx : X.1
          · have := hf.mp hx; omega
          · rfl
        simp [move,h,h']
      · have h' : X.1=false := hf.mpr (by omega)
        simp [move,h,h']
  cases hm : move d j with
  | none =>
    have hf : X.1=false := by
      cases hh : X.1
      · rfl
      · have := hValid.mp hh
        simp [hm] at this
    refine ⟨[0],X.2,by decide,?_,?_,fun p _ => hX p⟩
    · exact .more z0 (hNext 3 (by simp [hD,hf])) (.done z3)
    · simp [hX,hj]
  | some j' =>
    have hf : X.1=true := hValid.mpr (by rw [hm]; rfl)
    let Y := Wide.evaluate (if d=.left then .subtract else .add) (ev zero) idx true X.2
    have hLen : X.2.length=xs.length := Wide.eval_length ..
    have hBound := Counter.value_lt (column limit xs)
    rw [hk,show (column limit xs).length=xs.length from List.length_map ..] at hBound
    have hM : value (column idx Y.2)=j'.val := by
      exact address_arithmetic d idx X.2 j j' (by rwa [hX])
        (by rwa [hX]) (by rw [hLen]; omega) hm hD
    have hStep : Wide.nextLive (advanceAddress d limit idx) inp ⟨1,i,X.2⟩ 0=
        some ⟨2,i,Y.2⟩ := by
      simp [Wide.nextLive,advanceAddress,Wide.Command.effect,Y,move]
    exact ⟨[0,0],Y.2,by decide,
      .more z0 (hNext 1 (by simp [hD,hf])) (.more z1 hStep (.done z2)),
      hM,fun p hp => (Wide.other_column _ _ _ _ _ _ hp).trans (hX p)⟩

abbrev addressMoveSize := 4*Wide.size slots

def addressMoveCommand (d : Direction) (limit idx : Fin slots) : Source addressMoveSize 2 :=
  singleChoice (Wide.drive (advanceAddress d limit idx)) 2

def addressMoveStop : Fin addressMoveSize → Bool := Wide.nodeExit addressMoveExit

def addressMoveForm {n : ℕ} (d : Direction) (limit idx : Fin slots) (p : Fin 4)
    (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol) : Config addressMoveSize n :=
  Wide.driveStart (advanceAddress d limit idx) p i (2*(base+1)) t

theorem address_move_replay {k n N base W : ℕ} (d : Direction) (limit idx : Fin slots)
    (hz : ev zero≠idx) (hd : ev dim≠idx) (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N base W) (j : Fin k) (hJ : value (column idx B.rows)=j.val)
    (hK : value (column limit B.rows)=k-1) :
    ∃ (w : List (Fin 2)) (V : Bank N base W),
      w.length≤2*(4*(slots*W)+3) ∧
      FirstExit (addressMoveCommand d limit idx) inp addressMoveStop
        (addressMoveForm d limit idx 0 i base B.tape) w
        (addressMoveForm d limit idx (if (move d j).isSome then 2 else 3) i base V.tape) ∧
      BoundedTrace (addressMoveCommand d limit idx) inp (2*(base+1+C*W))
        (addressMoveForm d limit idx 0 i base B.tape) w ∧
      value (column idx V.rows)=((move d j).map Fin.val).getD j.val ∧
      ∀ p, p≠idx → column p V.rows=column p B.rows := by
  obtain ⟨w,ys,hl,hw,hJ',hFrame⟩ := address_move_until d limit idx inp i j B.rows B.zeroed hJ hK
  obtain ⟨xs,V,hV,hl',he,hb⟩ := bank_controller_replay B hw (hFrame _ hz) (hFrame _ hd)
  exact ⟨xs,V,hl'.trans (Nat.mul_le_mul_right _ hl),he,hb,by rwa [hV],fun p hp => by rw [hV,hFrame p hp]⟩

theorem address_move_first_return {k n N base W : ℕ} (d : Direction) (limit idx : Fin slots)
    (hz : ev zero≠idx) (hd : ev dim≠idx) (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N base W) (j : Fin k) (hJ : value (column idx B.rows)=j.val)
    (hK : value (column limit B.rows)=k-1)
    {xs : List (Fin 2)} {p : Config addressMoveSize n}
    (h : FirstExit (addressMoveCommand d limit idx) inp addressMoveStop
      (addressMoveForm d limit idx 0 i base B.tape) xs p) :
    ∃ V : Bank N base W,
      p=addressMoveForm d limit idx (if (move d j).isSome then 2 else 3) i base V.tape ∧
      value (column idx V.rows)=((move d j).map Fin.val).getD j.val ∧
      ∀ p, p≠idx → column p V.rows=column p B.rows := by
  obtain ⟨_,V,_,he,_,hj',hf⟩ := address_move_replay d limit idx hz hd inp i B j hJ hK
  exact ⟨V,h.same_result (fun _ _ _ => by simp [addressMoveCommand]) he,hj',hf⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
