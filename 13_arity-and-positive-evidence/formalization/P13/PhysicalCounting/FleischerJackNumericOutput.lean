import P13.PhysicalCounting.FleischerJackSourceRead

/-! A register-level spelling of every bit of the printed
Fleischer--Jack output. The scheduler enumerates one absolute payload
index and then writes the three unary fields. No output table is
needed to evaluate an individual index. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open DiagnosticColumns

def fjStates (n : ℕ) : ℕ := n*n+1
def fjLabels (n m : ℕ) : ℕ := m*n+2
def fjWidth (n : ℕ) : ℕ := tableBitWidth (fjStates n)
def fjBits (n m : ℕ) : ℕ := fjStates n*(fjLabels n m*fjWidth n)

def fjNumericBit (n m q₀ : ℕ) (step : ℕ→ℕ→ℕ) (final : ℕ→Bool) (index : ℕ) : Bool :=
  let w := fjWidth n
  let b := fjLabels n m*w
  let p := index/b
  let letter := (index%b)/w
  let j := (index%b)%w
  ((FleischerJack.numericJob n m p letter).result n q₀ step final).testBit j

def fjNumericPayload (n m q₀ : ℕ) (step : ℕ→ℕ→ℕ) (final : ℕ→Bool) : List Bool :=
  List.ofFn fun i : Fin (fjBits n m) => fjNumericBit n m q₀ step final i.val

def fjNumericFooter (n m : ℕ) : List Bool :=
  (false::List.replicate (fjStates n) true)++(false::List.replicate (fjLabels n m) true)++
    (false::List.replicate (fjWidth n) true)

def fjNumericEncoding (n m q₀ : ℕ) (step : ℕ→ℕ→ℕ) (final : ℕ→Bool) : List Bool :=
  fjNumericPayload n m q₀ step final ++ fjNumericFooter n m

theorem fj_numeric_bit_at {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (idx : Fin (fjBits n m)) :
    fjNumericBit n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final) idx.val =
    raw (table_bit_width_fits (by omega))
      (FleischerJack.table d q₀ final) idx := by
  let pa := (finProdFinEquiv (m:=fjStates n) (n:=fjLabels n m*fjWidth n)).symm idx
  let ab := (finProdFinEquiv (m:=fjLabels n m) (n:=fjWidth n)).symm pa.2
  have hp : pa.1.val=idx.val/(fjLabels n m*fjWidth n) := by rw [show pa=(_,_) from finProdFinEquiv_symm_apply _]; rfl
  have hr : pa.2.val=idx.val%(fjLabels n m*fjWidth n) := by rw [show pa=(_,_) from finProdFinEquiv_symm_apply _]; rfl
  have ha : ab.1.val=pa.2.val/fjWidth n := by rw [show ab=(_,_) from finProdFinEquiv_symm_apply _]; rfl
  have hb : ab.2.val=pa.2.val%fjWidth n := by rw [show ab=(_,_) from finProdFinEquiv_symm_apply _]; rfl
  change fjNumericBit n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final) idx.val =
    (FleischerJack.table d q₀ final pa.1 ab.1).val.testBit ab.2.val
  unfold fjNumericBit
  dsimp only
  rw [←hp,←hr,←ha,←hb,FleischerJack.numeric_cell_value]

theorem fj_numeric_encoding_exact {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool) :
    fjNumericEncoding n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final) =
      encodeTableFooter (tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)) := by
  rw [encode_table_footer_prefix]
  have h : fjNumericPayload n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final) =
      (tableFooterOf (by unfold fjStates; omega : 0<fjStates n) (FleischerJack.table d q₀ final)).payload := by
    unfold fjNumericPayload tableFooterOf
    exact congrArg List.ofFn (funext (fj_numeric_bit_at d q₀ final))
  simp only [fjNumericEncoding,h,fjNumericFooter,tableFooterOf,fjStates,fjLabels,fjWidth,List.append_assoc]

theorem fj_output_address_envelope {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (ell : ℕ) (h : (encodeDfaSource d q₀ final).length+2≤2^ell) :
    (fjNumericEncoding n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final)).length <
      2^(6*ell+3) := by
  have hd : n+m+2≤(encodeDfaSource d q₀ final).length+2 := by
    rw [dfa_source_length]
    omega
  have hc := fleischer_jack_footer_length_le d q₀ final
  have hu : (n+m+2)^6≤(2^ell)^6 := Nat.pow_le_pow_left (hd.trans h) 6
  have hv : 6*(2^ell)^6<2^(6*ell+3) := by
    rw [←pow_mul,Nat.mul_comm ell 6,pow_add]
    change 6*(2:ℕ)^(6*ell)<2^(6*ell)*8
    have hp : 0<(2:ℕ)^(6*ell) := Nat.two_pow_pos _
    omega
  rw [fj_numeric_encoding_exact]
  exact (hc.trans (Nat.mul_le_mul_left 6 hu)).trans_lt hv

end P13.Diagnostics.Indexed.PhysicalAdapter
