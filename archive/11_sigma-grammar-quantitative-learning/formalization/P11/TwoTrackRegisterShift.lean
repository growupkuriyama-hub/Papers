import P11.TwoTrackPaddedConfigurations

/-! A literal left shift of one packed work word. A same-column
addition acts as a shift modulo the bank width; its finite-control
carry is exactly the former high bit. This is a primitive for
a physical bit selection routine, not an abstract tape oracle. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open Counter (value)
open Wide (Row column)

def shiftLeft (dst : Fin slots) : Wide.Command slots := ⟨.add,dst,dst,false⟩

theorem shift_value (dst : Fin slots) (xs : List (Row slots)) :
    value (column dst ((shiftLeft dst).effect xs).2)=(2*value (column dst xs))%2^xs.length ∧
      (((shiftLeft dst).effect xs).1=true ↔ 2^xs.length≤2*value (column dst xs)) := by
  let o := (shiftLeft dst).effect xs
  let x := value (column dst xs)
  let y := value (column dst o.2)
  let m := 2^xs.length
  have hy : y<m := by
    have h := Counter.value_lt (column dst o.2)
    simpa only [column,List.length_map,show o.2.length=xs.length from Wide.eval_length ..,m,y] using h
  have h := Wide.add_value dst dst false xs
  change y+m*Register.bit o.1=x+x+Register.bit false at h
  change y=2*x%m ∧ (o.1=true ↔ m≤2*x)
  cases hf : o.1 with
  | false =>
    rw [hf] at h
    simp [Register.bit] at h
    have hx : 2*x=y := by omega
    rw [hx,Nat.mod_eq_of_lt hy]
    simp [show ¬m≤y by omega]
  | true =>
    rw [hf] at h
    simp [Register.bit] at h
    have hx : 2*x=y+m := by omega
    rw [hx,Nat.add_mod_right,Nat.mod_eq_of_lt hy]
    simp

private theorem high_bit {m x : ℕ} (h : x<2^(m+1)) :
    x.testBit m=true ↔ 2^(m+1)≤2*x := by
  let p := (2:ℕ)^m
  have h₁ : 0<p := Nat.two_pow_pos _
  have hp : 2^(m+1)=p*2 := by rw [pow_succ]
  have h₂ : x/p<2 := (Nat.div_lt_iff_lt_mul h₁).mpr (by rwa [Nat.mul_comm,←hp])
  rw [Nat.testBit_to_div_mod,decide_eq_true_eq]
  change x/p%2=1 ↔ 2^(m+1)≤2*x
  rw [Nat.mod_eq_of_lt h₂,hp]
  constructor
  · intro hx
    have hh : 1≤x/p := hx.ge
    have he := (Nat.le_div_iff_mul_le h₁).mp hh
    omega
  · intro hx
    have hh : 1*p≤x := by omega
    have hq := (Nat.le_div_iff_mul_le h₁).mpr hh
    omega

theorem shift_out_bit (dst : Fin slots) (xs : List (Row slots)) (hW : 0<xs.length) :
    ((shiftLeft dst).effect xs).1=(value (column dst xs)).testBit (xs.length-1) := by
  have h := (shift_value dst xs).2
  have hl : (xs.length-1)+1=xs.length := by omega
  have hx : value (column dst xs)<2^xs.length := by
    simpa only [column,List.length_map] using Counter.value_lt (column dst xs)
  have he := high_bit (m:=xs.length-1) (by rwa [hl] : value (column dst xs)<2^(xs.length-1+1))
  rw [hl] at he
  exact Bool.eq_iff_iff.mpr (h.trans he.symm)

/-- One real ALU scan performs the truncating left shift, exposing
the shifted-out bit and leaving all other register columns intact. -/
theorem shift_physical_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (dst : Fin slots) (hW : 0<W) (hz : ev zero≠dst) (hd : ev dim≠dst) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤4*(slots*W)+3 ∧
      FirstExit (shiftLeft dst).macro inp (Wide.exit (C:=slots))
        (censusArithStart (shiftLeft dst) i b B.tape) w
        (censusArithResult ((value (column dst B.rows)).testBit (W-1)) i b V.tape) ∧
      BoundedTrace (shiftLeft dst).macro inp (2*(b+1+C*W))
        (censusArithStart (shiftLeft dst) i b B.tape) w ∧
      value (column dst V.rows)=(2*value (column dst B.rows))%2^W ∧
      (∀ p, p≠dst → column p V.rows=column p B.rows) := by
  obtain ⟨w,V,hl,hf,hs,hr,hkeep⟩ := census_arithmetic_replay inp i B (shiftLeft dst) hz hd
  have hh := shift_out_bit dst B.rows (by rwa [B.width])
  rw [B.width] at hh
  rw [hh] at hf
  exact ⟨w,V,hl,hf,hs,by rw [hr, (shift_value dst B.rows).1,B.width],hkeep⟩

theorem shift_physical_first_return {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (dst : Fin slots) (hW : 0<W) (hz : ev zero≠dst) (hd : ev dim≠dst)
    {w : List (Fin 2)} {p : Config (Wide.size slots) n}
    (h : FirstExit (shiftLeft dst).macro inp (Wide.exit (C:=slots))
      (censusArithStart (shiftLeft dst) i b B.tape) w p) :
    ∃ V : Bank N b W,
      p=censusArithResult ((value (column dst B.rows)).testBit (W-1)) i b V.tape ∧
      value (column dst V.rows)=(2*value (column dst B.rows))%2^W ∧
      (∀ q, q≠dst → column q V.rows=column q B.rows) := by
  obtain ⟨_,V,_,hf,_,hr,hcols⟩ := shift_physical_replay inp i B dst hW hz hd
  exact ⟨V,h.same_result (census_arithmetic_blind inp (shiftLeft dst)) hf,hr,hcols⟩

theorem shifted_index (x w j : ℕ) (hj : j<w) :
    ((2^(w-1-j)*x)%2^w).testBit (w-1)=x.testBit j := by
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_mul]
  simp [show w-1<w by omega,show w-1-j≤w-1 by omega,show w-1-(w-1-j)=j by omega]

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
