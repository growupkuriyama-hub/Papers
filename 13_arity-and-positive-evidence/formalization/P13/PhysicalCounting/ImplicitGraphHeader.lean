import P13.PhysicalCounting.ImplicitGraphDecode
import P13.PhysicalCounting.RegisterPowerTwo

/-! A prepared physical header for the implicit DFA writer. The
configuration bases are independent of the expanded graph dimensions.
The initialization never scans the virtual graph. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev implicitRadixInput : Fin 128 := 81
abbrev implicitRadixWork : Fin 128 := 82
abbrev implicitRadixTape : Fin 128 := 83
abbrev implicitMachineCount : Fin 128 := 84
abbrev implicitMachineStart : Fin 128 := 85
abbrev implicitTapeSpan : Fin 128 := 86
abbrev implicitStateSpan : Fin 128 := 87

theorem implicit_start_ordinal {q c N k : ℕ} (M : Program q c) :
    (dagFirst (n:=N) (k:=k) M).val=2+M.initial.val*((N+2)*((k+1)*2^(k+1))) := by
  have h : P11.Complexity.WorkTape.first q c N k M=activeRank M.initial 0 0 (0 : Fin (2^(k+1))) := by
    apply (packedCodec q N k).injective
    apply (decode q N k).injective
    have hA : decode q N k (packedCodec q N k (P11.Complexity.WorkTape.first q c N k M))=start M := by
      simp [packedCodec,P11.Complexity.WorkTape.first]
    have hB : decode q N k (packedCodec q N k
        (activeRank M.initial 0 0 (0 : Fin (2^(k+1)))))=start M := by
      rw [activeRank_decode]
      change some (some (M.initial,0,0,tapeCodec (k+1) (0 : Fin (2^(k+1)))))=start M
      have he : tapeCodec (k+1) (0 : Fin (2^(k+1)))=(fun _ => false) := by
        funext j
        rw [tapeCodec_bit]
        change ((0:ℕ)%(2^(k+1))).testBit j.val=false
        simp
      rw [he]
      rfl
    exact hA.trans hB.symm
  change (P11.Complexity.WorkTape.first q c N k M).val+P11.Complexity.WorkTape.size q N k*0=_
  rw [h,activeRank_value]
  simp only [Nat.mul_zero,Nat.add_zero,Fin.val_zero,Nat.zero_add]
  ring

def implicitHeaderPlan : List BankInstruction :=
  [.copy initZero implicitTapeSpan,.mulAdd implicitRadixWork implicitRadixTape implicitTapeSpan,
   .copy initZero implicitStateSpan,.mulAdd implicitRadixInput implicitTapeSpan implicitStateSpan,
   .copy initZero implicitStateCount,.mulAdd implicitMachineCount implicitStateSpan implicitStateCount,
   .inc implicitStateCount,.inc implicitStateCount,
   .copy initZero initN,.mulAdd implicitStateCount implicitStateCount initN,.copy initN initM,
   .copy initZero initStartState,.mulAdd implicitMachineStart implicitStateSpan initStartState,
   .inc initStartState,.inc initStartState,
   .copy initZero initW,.inc initW,.copy initZero fjOutputOrdinal]

def implicitHeader : BankPhase := bankPlan implicitHeaderPlan

private theorem implicit_header_safe {q c N k W : ℕ} (M : Program q c) (v : BankNumbers)
    (h0 : v initZero=0) (hI : v implicitRadixInput=N+2) (hJ : v implicitRadixWork=k+1)
    (hP : v implicitRadixTape=2^(k+1)) (hC : v implicitMachineCount=q)
    (hInit : v implicitMachineStart=M.initial.val) (hFit : width q N k<2^W) :
    bankPlanSafe W implicitHeaderPlan v := by
  let a := (k+1)*2^(k+1)
  let b := (N+2)*a
  let s := P11.Complexity.WorkTape.size q N k
  have hq : 0<q := Nat.zero_lt_of_lt M.initial.isLt
  have hs : 0<s := by unfold s P11.Complexity.WorkTape.size; omega
  have hSquare : s*s<2^W := (clocked_width_square q N k) ▸ hFit
  have hS : s<2^W := (Nat.le_mul_of_pos_left _ hs).trans_lt hSquare
  have hBA : a≤b := Nat.le_mul_of_pos_left _ (by omega : 0<N+2)
  have hB : b≤q*b := Nat.le_mul_of_pos_left _ hq
  have hFormula : s=q*b+1+1 := rfl
  have hA : a<2^W := by omega
  have hB' : b<2^W := by omega
  have hC' : q*b<2^W := by omega
  have hC1 : q*b+1<2^W := by omega
  have hCS : q*b+1+1<2^W := by omega
  have hInitBound : 2+M.initial.val*b<2^W := by
    have h := M.initial.isLt
    have hM := Nat.mul_le_mul_right b h.le
    omega
  have hStart0 : M.initial.val*b<2^W := by omega
  have hStart1 : M.initial.val*b+1<2^W := by omega
  have hStart2 : M.initial.val*b+1+1<2^W := by omega
  have hOne : 1<2^W := by omega
  have hW0 : W≠0 := by intro h; simp [h] at hOne
  simp (disch := decide) [implicitHeaderPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
    copyNumbers,productNumbers,h0,hI,hJ,hP,hC,hInit,hW0,←hFormula,←show b=(N+2)*a from rfl,←show a=(k+1)*2^(k+1) from rfl]
  repeat' first | assumption | constructor | decide

structure ImplicitHeaderValues {q c N k : ℕ} (M : Program q c) (v : BankNumbers) : Prop where
  inputRadix : v implicitRadixInput=N+2
  workRadix : v implicitRadixWork=k+1
  tapeRadix : v implicitRadixTape=2^(k+1)
  divisor : v implicitStateCount=P11.Complexity.WorkTape.size q N k
  stateCount : v initN=width q N k
  alphabet : v initM=width q N k
  inputWidth : v initW=1
  start : v initStartState=(dagFirst (n:=N) (k:=k) M).val
  ordinal : v fjOutputOrdinal=0
  zero : v initZero=0

set_option maxHeartbeats 1100000 in
theorem implicit_header_first {q c N k : ℕ} (M : Program q c) (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (h0 : bankNumbers ws initZero=0) (hI : bankNumbers ws implicitRadixInput=N+2)
    (hJ : bankNumbers ws implicitRadixWork=k+1) (hP : bankNumbers ws implicitRadixTape=2^(k+1))
    (hC : bankNumbers ws implicitMachineCount=q) (hInit : bankNumbers ws implicitMachineStart=M.initial.val)
    (hFit : width q N k<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ u out as pc, Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      ImplicitHeaderValues (N:=N) (k:=k) M (bankNumbers out) ∧
      FirstExit implicitHeader.source x implicitHeader.exit (bankAt implicitHeader.source.initial i b t) as
        (bankAt pc i b u) ∧ BoundedTrace implicitHeader.source x (b+1+128*ws.length)
        (bankAt implicitHeader.source.initial i b t) as := by
  obtain ⟨u,out,as,pc,hRows',hLen,hLeft,hRight,hNumbers,hExit,hTrace⟩ :=
    bank_plan_first implicitHeaderPlan x i b t ws hL hRows hR
      (implicit_header_safe M _ h0 hI hJ hP hC hInit hFit)
  refine ⟨u,out,as,pc,hRows',hLen,hLeft,hRight,?_,hExit,hTrace⟩
  rw [hNumbers]
  constructor <;>
    simp (disch := decide) [implicitHeaderPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,
      h0,hI,hJ,hP,hC,hInit,clocked_width_square,implicit_start_ordinal,P11.Complexity.WorkTape.size]
  omega

end P13.Diagnostics.ReachabilityDFA
