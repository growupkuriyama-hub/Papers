import P13.PhysicalCounting.FleischerJackPayloadCycle

/-! Iterate a physical payload cell writer, keeping the real
ordinal and emitting the exact suffix. The output history is
not consulted or represented in any work bank. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open P13.Diagnostics
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide TwoTrack.WriteOnlyOutput
open TwoTrack.Counter (value marker)
open DiagnosticColumns

def fjPayloadTail (f : ℕ→Bool) (idx : ℕ) : ℕ→List Bool
  | 0 => []
  | k+1 => f idx::fjPayloadTail f (idx+1) k

theorem fj_payload_tail_eq (f : ℕ→Bool) (idx count : ℕ) :
    fjPayloadTail f idx count=List.ofFn (fun k : Fin count => f (idx+k.val)) := by
  induction count generalizing idx with
  | zero => simp [fjPayloadTail]
  | succ k ih =>
    rw [fjPayloadTail,List.ofFn_succ,ih]
    simp [Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem fj_payload_pos (n m : ℕ) : 0<fjBits n m := by
  unfold fjBits
  exact Nat.mul_pos (by unfold fjStates; omega)
    (Nat.mul_pos (by unfold fjLabels; omega) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))

set_option maxHeartbeats 1800000 in
theorem fj_payload_loop_suffix {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (r idx b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hS : FjSourceRegisters ws n m q₀.val) (hP : FjPayloadRegisters ws n m idx)
    (hRemain : idx+(r+1)=fjBits n m)
    (hWI : tableBitWidth n<ws.length) (hWO : fjWidth n<ws.length)
    (hFit : (encodeDfaSource d q₀ final).length<2^ws.length) (hSize : fjStates n<2^ws.length)
    (hL : t b=marker) (hData : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    let digit := fjNumericBit n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final)
    ∃ u out debit pc, WriterCall fjPayloadLoop x fjCycleDone (b+1+128*ws.length) debit
      (alignedAt fjPayloadLoop.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
      (fjPayloadTail digit idx (r+1)) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      FjSourceRegisters out n m q₀.val ∧ FjPayloadRegisters out n m (fjBits n m) := by
  let x := dfaSourceInput d q₀ final
  let digit := fjNumericBit n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final)
  induction r generalizing idx t ws with
  | zero =>
    have hIdx : idx<fjBits n m := by omega
    obtain ⟨u,out,debit,pc,hC,_,hDone,hRows,hLen,hLeft,hRight,hSource,hPayload⟩ :=
      fj_payload_cycle_first d q₀ final idx b t ws hS hP hIdx hWI hWO hFit hSize hL hData hR
    have hEq : idx+1=fjBits n m := by omega
    have hStop : atExit fjCycleDone (alignedAt pc (n:=(encodeDfaSource d q₀ final).length) 0 (b+1) u)=true := by
      change fjCycleDone pc=true
      simp [hDone,hEq]
    have hRun := WriterCall.loop_finish hC hStop
    exact ⟨u,out,debit,pc,hRun,hRows,hLen,hLeft,hRight,hSource,hEq ▸ hPayload⟩
  | succ r ih =>
    have hIdx : idx<fjBits n m := by omega
    obtain ⟨tA,ys,e,pcA,hOne,hMore,hDone,hRowsA,hLenA,hLA,hRA,hSA,hPA⟩ :=
      fj_payload_cycle_first d q₀ final idx b t ws hS hP hIdx hWI hWO hFit hSize hL hData hR
    have hNe : idx+1≠fjBits n m := by omega
    have hNext : (idx+1)+(r+1)=fjBits n m := by omega
    obtain ⟨u,out,f,pc,hTail,hRowsB,hLenB,hLB,hRB,hSB,hPB⟩ :=
      ih (idx+1) tA ys hSA hPA hNext (by rwa [hLenA]) (by rwa [hLenA]) (by rwa [hLenA])
        (by rwa [hLenA]) hLA hRowsA (by rwa [hLenA])
    rw [hLenA] at hTail hRB
    have hAgain : atExit fjCycleAgain (alignedAt pcA (n:=(encodeDfaSource d q₀ final).length) 0 (b+1) tA)=true := by
      change fjCycleAgain pcA=true
      simp [hMore,hNe]
    have hStop : atExit fjCycleDone (alignedAt pcA (n:=(encodeDfaSource d q₀ final).length) 0 (b+1) tA)=false := by
      change fjCycleDone pcA=false
      simp [hDone,hNe]
    have hRun := WriterCall.loop_more 0 hOne hAgain hStop hTail
    exact ⟨u,out,e+f+1,pc,hRun,hRowsB,hLenB.trans hLenA,hLB,hRB,hSB,hPB⟩

theorem fj_payload_loop_first {n m : ℕ} (d : Fin n→Fin m→Fin n) (q₀ : Fin n) (final : Fin n→Bool)
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hS : FjSourceRegisters ws n m q₀.val) (hP : FjPayloadRegisters ws n m 0)
    (hWI : tableBitWidth n<ws.length) (hWO : fjWidth n<ws.length)
    (hFit : (encodeDfaSource d q₀ final).length<2^ws.length) (hSize : fjStates n<2^ws.length)
    (hL : t b=marker) (hData : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let x := dfaSourceInput d q₀ final
    ∃ u out debit pc, WriterCall fjPayloadLoop x fjCycleDone (b+1+128*ws.length) debit
      (alignedAt fjPayloadLoop.machine.initial 0 (b+1) t) (alignedAt pc 0 (b+1) u)
      (fjNumericPayload n m q₀.val (FleischerJack.numericStep d) (FleischerJack.numericFinal final)) ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      FjSourceRegisters out n m q₀.val ∧ FjPayloadRegisters out n m (fjBits n m) := by
  have hLen : fjBits n m-1+1=fjBits n m := Nat.sub_add_cancel (fj_payload_pos n m)
  obtain ⟨u,out,debit,pc,hRun,hRows,hLen',hLeft,hRight,hSource,hPayload⟩ :=
    fj_payload_loop_suffix d q₀ final (fjBits n m-1) 0 b t ws hS hP (by rw [zero_add,hLen])
      hWI hWO hFit hSize hL hData hR
  rw [hLen,fj_payload_tail_eq] at hRun
  exact ⟨u,out,debit,pc,(by simpa only [Nat.zero_add,fjNumericPayload] using hRun),
    hRows,hLen',hLeft,hRight,hSource,hPayload⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
