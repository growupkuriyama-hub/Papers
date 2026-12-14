import P13.PhysicalTableRead.TwoTrackBankDriver
import P13.PhysicalTableRead.WorkTapePackedArithmeticWrite

/-! A prepared masked update of a work register takes one existing
physical arithmetic sweep. The mask and old-bit flag are explicit
inputs: their preparation is not assumed to be done by this sweep. -/

namespace P11.Complexity.WorkTape.TwoTrack.Wide

open Counter (value)

def bitPatch {C : ℕ} (mask dst : Fin C) (old requested : Bool) : Command C :=
  if old=requested then ⟨.copy,dst,dst,false⟩
  else if requested then ⟨.add,mask,dst,false⟩
  else ⟨.subtract,mask,dst,false⟩

private theorem mask_le_with_set_bit (x j : ℕ) (h : x.testBit j=true) : 2^j≤x := by
  rw [Nat.testBit_to_div_mod,decide_eq_true_eq] at h
  have hh : 1≤x/2^j := by have := Nat.mod_le (x/2^j) 2; omega
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mp hh |>.trans' (by simp)

theorem bitPatch_value {C : ℕ} (mask dst : Fin C) (ws : List (Row C))
    {k : ℕ} (x : Fin (2^k)) (j : Fin k) (b : Bool)
    (hW : k≤ws.length)
    (hx : value (column dst ws)=x.val)
    (hm : value (column mask ws)=2^j.val) :
    let y := (bitPatch mask dst (x.val.testBit j.val) b).effect ws
    value (column dst y.2)=(packedWrite x j b).val ∧
    ∀ p, p≠dst → column p y.2=column p ws := by
  have hy : (packedWrite x j b).val<2^ws.length :=
    (packedWrite x j b).isLt.trans_le (Nat.pow_le_pow_right (by decide) hW)
  have hw := packed_write_arithmetic x j b
  by_cases hb : x.val.testBit (j : ℕ)=b
  · rw [if_pos hb] at hw
    simp only [bitPatch,hb,if_pos rfl,if_true,Command.effect]
    exact ⟨by rw [copy_destination,hx,hw],fun p hp => other_column _ _ _ _ _ _ hp⟩
  · rw [if_neg hb] at hw
    cases b with
    | false =>
      have hge := mask_le_with_set_bit _ _ (Bool.eq_true_of_not_eq_false hb)
      change (packedWrite x j false).val=x.val-2^j.val at hw
      simp only [bitPatch,if_neg hb,Bool.false_eq_true,if_false,Command.effect]
      let y := evaluate .subtract mask dst false ws
      have hS := subtract_value mask dst false ws
      rw [hx,hm] at hS
      have hY := Counter.value_lt (column dst y.2)
      have hLen : (column dst y.2).length=ws.length := by
        simp only [column,List.length_map,y,eval_length]
      rw [hLen] at hY
      change value (column dst y.2)+2^j.val+Register.bit false=x.val+2^ws.length*Register.bit y.1 at hS
      refine ⟨?_,fun p hp => other_column _ _ _ _ _ _ hp⟩
      change value (column dst y.2)=(packedWrite x j false).val
      rw [hw]
      cases hf : y.1 <;> simp only [hf,Register.bit,Bool.false_eq_true,if_false,if_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hS <;> omega
    | true =>
      change (packedWrite x j true).val=x.val+2^j.val at hw
      rw [hw] at hy
      simp only [bitPatch,if_neg hb,if_true,Command.effect]
      let y := evaluate .add mask dst false ws
      have hA := add_value mask dst false ws
      rw [hx,hm] at hA
      change value (column dst y.2)+2^ws.length*Register.bit y.1=x.val+2^j.val+Register.bit false at hA
      refine ⟨?_,fun p hp => other_column _ _ _ _ _ _ hp⟩
      change value (column dst y.2)=(packedWrite x j true).val
      rw [hw]
      cases hf : y.1 <;> simp only [hf,Register.bit,Bool.false_eq_true,if_false,if_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hA <;> omega

open Counter (marker)
open P11.FixedTyping.LabelledGraph

/-- Literal fixed-binary replay for the prepared bit update. The
known old bit chooses a command; the bank already holds the mask.
This proves an accepting sweep and its all-prefix space bound,
not a blank-start mask constructor or a caller first-return link. -/
theorem compiled_bitPatch {C c n k : ℕ} (mask dst : Fin C) (a : Fin c)
    (input : Fin n → Bool) (i : Fin (n+2)) (base : ℕ) (t : ℕ → Symbol)
    (ws : List (Row C)) (hl : t base=marker) (ht : Rows t (base+1) ws)
    (hr : t (base+1+C*ws.length)=marker)
    (x : Fin (2^k)) (j : Fin k) (b : Bool)
    (hW : k≤ws.length) (hx : value (column dst ws)=x.val)
    (hm : value (column mask ws)=2^j.val) :
    let op := bitPatch mask dst (x.val.testBit j.val) b
    let q := op.effect ws
    ∃ (choices : List (Fin c)) (u : ℕ → Symbol), choices.length≤16*(C*ws.length)+8 ∧
      Within (compile (op.macro (c:=c))) input (2*(base+1+C*ws.length)+1)
        (encode (active (ready op.src op.flag) i (base+1) t)) choices ∧
      read (unboundedStep (compile (op.macro (c:=c))) input)
        (encode (active (ready op.src op.flag) i (base+1) t)) choices =
          encode (active (done q.1) i base u) ∧
      Rows u (base+1) q.2 ∧ value (column dst q.2)=(packedWrite x j b).val ∧
      (∀ p, p≠dst → column p q.2=column p ws) ∧
      (∀ p, p≤base ∨ base+C*ws.length<p → u p=t p) := by
  let op := bitPatch mask dst (x.val.testBit j.val) b
  obtain ⟨choices,u,hLen,hWithin,hRead,hRows,hOut⟩ :=
    compiled_bank_op op.mode op.src op.dst op.flag a input i base t ws hl ht hr
  have hV := bitPatch_value mask dst ws x j b hW hx hm
  exact ⟨choices,u,hLen,hWithin,hRead,hRows,hV.1,hV.2,hOut⟩

end P11.Complexity.WorkTape.TwoTrack.Wide
