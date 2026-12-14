import P13.LogspaceRuntime.BoundedWorkTape
import Mathlib.Data.Nat.Bitwise

/-! The packed machine step reads and changes one work bit by bounded
integer operations. No finite-function array or recursive tape decoder
is needed to evaluate a configuration-graph edge. -/
namespace P11.Complexity.WorkTape

theorem tapeCodec_bit (k : ℕ) (x : Fin (2^k)) (j : Fin k) :
    tapeCodec k x j = x.val.testBit j.val := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · change finTwoEquiv x.modNat = x.val.testBit 0
      rw [Nat.testBit_to_div_mod,pow_zero,Nat.div_one]
      apply Bool.eq_iff_iff.mpr
      simp only [finTwoEquiv,Equiv.coe_fn_mk,beq_iff_eq,decide_eq_true_eq]
      exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
    · change tapeCodec k x.divNat i = x.val.testBit (i.val+1)
      rw [ih,Nat.testBit_succ]
      rfl

def packedWrite {k : ℕ} (x : Fin (2^k)) (j : Fin k) (b : Bool) : Fin (2^k) :=
  if x.val.testBit j.val=b then x
  else ⟨x.val ^^^ (2^j.val),Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) j.isLt)⟩

theorem tapeCodec_write {k : ℕ} (x : Fin (2^k)) (j : Fin k) (b : Bool) :
    tapeCodec k (packedWrite x j b) = write (tapeCodec k x) j b := by
  funext i
  rw [tapeCodec_bit,write,tapeCodec_bit]
  by_cases h : x.val.testBit j.val=b
  · unfold packedWrite
    rw [if_pos h]
    by_cases he : i=j
    · subst i; simp [h]
    · simp [he]
  · unfold packedWrite
    rw [if_neg h]
    change (x.val ^^^ (2^j.val)).testBit i.val = if i=j then b else x.val.testBit i.val
    rw [Nat.testBit_xor]
    by_cases he : i=j
    · subst i
      rw [if_pos rfl,Nat.testBit_two_pow_self]
      cases hb : x.val.testBit j.val <;> cases b <;> simp_all
    · rw [if_neg he,Nat.testBit_two_pow_of_ne (fun h' => he (Fin.ext h'.symm))]
      simp

abbrev Packed (q n k : ℕ) :=
  Option (Option (Fin q × Fin (n+2) × Fin (k+1) × Fin (2^(k+1))))

def decode (q n k : ℕ) : Packed q n k ≃ State q n k :=
  ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
    ((Equiv.refl _).prodCongr (tapeCodec (k+1))))).optionCongr.optionCongr

def packedCodec (q n k : ℕ) : Fin (size q n k) ≃ Packed q n k :=
  (codec q n k).trans (decode q n k).symm

/-- A fixed number of bounded words suffices for this local transition.
The read-only input supplies at most one symbol. -/
def packedStep {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Packed q n k → Fin c → Packed q n k
  | none, _ => none
  | some none, _ => some none
  | some (some (control,i,j,tape)), a =>
    match M.action control (readInput input i) (tape.val.testBit j.val) a with
    | .accept => none
    | .reject => some none
    | .next control' data di dj =>
      match move di i, move dj j with
      | some i', some j' => some (some (control',i',j',packedWrite tape j data))
      | _, _ => some none

theorem decode_step {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (p : Packed q n k) (a : Fin c) :
    decode q n k (packedStep M input p a) = step M input (decode q n k p) a := by
  rcases p with _ | (_ | ⟨control,i,j,tape⟩)
  · rfl
  · rfl
  · have hd : decode q n k (some (some (control,i,j,tape))) =
        some (some (control,i,j,tapeCodec (k+1) tape)) := rfl
    rw [hd]
    simp only [packedStep,step,tapeCodec_bit]
    cases M.action control (readInput input i) (tape.val.testBit j.val) a with
    | accept => rfl
    | reject => rfl
    | next control' data di dj =>
      cases hi : move di i <;> cases hj : move dj j <;> simp only [hi,hj]
      · rfl
      · rfl
      · rfl
      · rename_i i' j'
        change some (some (control',i',j',tapeCodec (k+1) (packedWrite tape j data))) =
          some (some (control',i',j',write (tapeCodec (k+1) tape) j data))
        rw [tapeCodec_write]

def packedOrdinalStep {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (p : Fin (size q n k)) (a : Fin c) : Fin (size q n k) :=
  (packedCodec q n k).symm (packedStep M input (packedCodec q n k p) a)

theorem packedOrdinalStep_eq {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (p : Fin (size q n k)) (a : Fin c) :
    packedOrdinalStep M input p a = ordinalStep M input p a := by
  apply (codec q n k).injective
  have h (i : Fin (size q n k)) :
      decode q n k (packedCodec q n k i) = codec q n k i := by simp [packedCodec]
  rw [← h (packedOrdinalStep M input p a),packedOrdinalStep,Equiv.apply_symm_apply,
    decode_step,h,ordinalStep,Equiv.apply_symm_apply]

end P11.Complexity.WorkTape
