import P13.PhysicalCounting.FleischerJackRawSourceSyntax
import P13.PhysicalCounting.DiagnosticBankPlan
import P13.PhysicalCounting.DiagnosticWidthBank
import Mathlib.Tactic.Linarith

/-! Compute the actual source payload length in a physical bank.
The final-state vector contributes n further bits *after* the
transition prefix; the latter's length is preserved for its sweep. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev sourceFlagUnit : Fin 128 := 88
abbrev sourceFullPayload : Fin 128 := 89

def sourceShapePlan : List BankInstruction :=
  [.copy initZero strideCol,.mulAdd initM initW strideCol,
   .copy initZero payloadLenCol,.mulAdd initN strideCol payloadLenCol,
   .copy initZero sourceFlagUnit,.inc sourceFlagUnit,
   .copy payloadLenCol sourceFullPayload,.mulAdd initN sourceFlagUnit sourceFullPayload]

def sourceShapeBank := bankPlan sourceShapePlan

def SourceShapeTemp (r : Fin 128) : Prop :=
  r=strideCol ∨ r=payloadLenCol ∨ r=sourceFlagUnit ∨ r=sourceFullPayload ∨ r=productScratch

theorem source_shape_fits {N W n m w : ℕ}
    (hn : n≤N) (hm : m≤N) (hw : w≤N) (hW : 3*Length.width N+1≤W) :
    m*w<2^W ∧ n*(m*w)<2^W ∧ n*(m*w)+n<2^W := by
  have hStep : N+1≤2^Length.width N := Length.fits_width N
  have hCube : (N+1)^3≤2^(3*Length.width N) := by
    calc
      _ ≤ (2^Length.width N)^3 := Nat.pow_le_pow_left hStep _
      _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have hBound := hCube.trans (Nat.pow_le_pow_right (by decide) (by omega : 3*Length.width N≤W))
  have hMul := Nat.mul_le_mul hm hw
  have hLen := (Nat.mul_le_mul hn hMul)
  have hStrict : n*(m*w)+n<2^W :=
    (Nat.add_le_add hLen hn).trans_lt (lt_of_lt_of_le (by nlinarith) hBound)
  have hStride : m*w<2^W := hMul.trans_lt (lt_of_lt_of_le (by nlinarith) hBound)
  exact ⟨hStride,(Nat.le_add_right ..).trans_lt hStrict,hStrict⟩

theorem source_shape_plan_safe (W : ℕ) (v : BankNumbers) (hz : v initZero=0)
    (hStride : v initM*v initW<2^W)
    (hTrans : v initN*(v initM*v initW)<2^W)
    (hFull : v initN*(v initM*v initW)+v initN<2^W) (hW : 0<W) :
    bankPlanSafe W sourceShapePlan v := by
  simp (disch := decide) [sourceShapePlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
    copyNumbers,productNumbers,hz,hStride,hTrans,hFull]
  have hnz : W≠0 := by omega
  repeat' first | exact hnz | constructor | decide

theorem source_shape_plan_values (v : BankNumbers) (hz : v initZero=0) :
    let u := bankPlanEffect sourceShapePlan v
    u strideCol=v initM*v initW ∧
    u payloadLenCol=v initN*(v initM*v initW) ∧
    u sourceFullPayload=v initN*(v initM*v initW)+v initN := by
  simp (disch := decide) [sourceShapePlan,bankPlanEffect,BankInstruction.effect,
    copyNumbers,productNumbers,hz]

theorem source_shape_plan_frame (v : BankNumbers) (r : Fin 128) (h : ¬SourceShapeTemp r) :
    bankPlanEffect sourceShapePlan v r=v r := by
  simp only [SourceShapeTemp,not_or] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  simp [sourceShapePlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,
    Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3,
    Function.update_of_ne h4,Function.update_of_ne h5]

theorem source_shape_bank_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0)
    (hn : bankNumbers ws initN≤N) (hm : bankNumbers ws initM≤N) (hw : bankNumbers ws initW≤N)
    (hW : 3*Length.width N+1≤ws.length) :
    let cap := b+1+128*ws.length
    let v := bankNumbers ws
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin sourceShapeBank.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      bankNumbers zs strideCol=v initM*v initW ∧
      bankNumbers zs payloadLenCol=v initN*(v initM*v initW) ∧
      bankNumbers zs sourceFullPayload=v initN*(v initM*v initW)+v initN ∧
      (∀ r,¬SourceShapeTemp r → bankNumbers zs r=v r) ∧
      FirstExit sourceShapeBank.source x sourceShapeBank.exit
        (bankAt sourceShapeBank.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace sourceShapeBank.source x cap (bankAt sourceShapeBank.source.initial i b t) as := by
  obtain ⟨hS,hT,hF⟩ := source_shape_fits hn hm hw hW
  obtain ⟨u,zs,as,p,hR,hLen,hL,hTop,hNum,hE,hB⟩ := bank_plan_first sourceShapePlan x i b t ws hl hRows hr
    (source_shape_plan_safe ws.length _ hz hS hT hF (by omega))
  obtain ⟨hs,ht,hf⟩ := source_shape_plan_values (bankNumbers ws) hz
  refine ⟨u,zs,as,p,hR,hLen,hL,hTop,?_,?_,?_,?_,hE,hB⟩
  · rwa [hNum]
  · rwa [hNum]
  · rwa [hNum]
  · intro r h
    rw [hNum,source_shape_plan_frame _ _ h]

end P13.Diagnostics.Indexed.PhysicalAdapter
