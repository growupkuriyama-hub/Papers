import P13.PhysicalCounting.FleischerJackRawSourceShape
import Mathlib.Tactic.Linarith

/-! Form the expected length of the whole encoded source. Four unary
separators and the start numeral must be included; omitting them
would only check the target's three-field convention. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

def sourceExpectedLength (v : BankNumbers) : ℕ :=
  v sourceFullPayload+v initN+v initM+v initW+v initStartState+4

def sourceLengthPlan : List BankInstruction :=
  [.copy initZero sourceFlagUnit,.inc sourceFlagUnit,
   .copy sourceFullPayload totalCol,
   .mulAdd initN sourceFlagUnit totalCol,.mulAdd initM sourceFlagUnit totalCol,
   .mulAdd initW sourceFlagUnit totalCol,.mulAdd initStartState sourceFlagUnit totalCol,
   .inc totalCol,.inc totalCol,.inc totalCol,.inc totalCol]

def sourceLengthBank := bankPlan sourceLengthPlan

def SourceLengthTemp (r : Fin 128) : Prop :=
  r=totalCol ∨ r=sourceFlagUnit ∨ r=productScratch

theorem source_expected_fits {N W n m w s P : ℕ}
    (hn : n≤N) (hm : m≤N) (hw : w≤N) (hs : s≤N)
    (hP : P=n*(m*w)+n) (hW : 4*(Length.width N+1)≤W) :
    P+n+m+w+s+4<2^W := by
  have hFit := Length.fits_width N
  have he : N+2≤2^(Length.width N+1) := by rw [Nat.pow_succ]; omega
  have hB : (N+2)^4≤2^W := by
    calc
      _ ≤ (2^(Length.width N+1))^4 := Nat.pow_le_pow_left he _
      _ = 2^(4*(Length.width N+1)) := by rw [←pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hW
  have hProd : n*(m*w)≤N*(N*N) := Nat.mul_le_mul hn (Nat.mul_le_mul hm hw)
  have hSum : P+n+m+w+s+4≤N*(N*N)+5*N+4 := by omega
  exact hSum.trans_lt (lt_of_lt_of_le (by nlinarith) hB)

theorem source_length_plan_safe (W : ℕ) (v : BankNumbers) (hz : v initZero=0)
    (hFit : sourceExpectedLength v<2^W) :
    bankPlanSafe W sourceLengthPlan v := by
  have hPos : W≠0 := by
    intro h
    subst W
    simp [sourceExpectedLength] at hFit
  simp (disch := decide) [sourceLengthPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
    copyNumbers,productNumbers,hz,hPos]
  unfold sourceExpectedLength at hFit
  repeat' first | constructor | decide | omega

theorem source_length_plan_value (v : BankNumbers) (hz : v initZero=0) :
    bankPlanEffect sourceLengthPlan v totalCol=sourceExpectedLength v := by
  simp (disch := decide) [sourceLengthPlan,bankPlanEffect,BankInstruction.effect,
    copyNumbers,productNumbers,hz,sourceExpectedLength]

theorem source_length_plan_frame (v : BankNumbers) (r : Fin 128) (h : ¬SourceLengthTemp r) :
    bankPlanEffect sourceLengthPlan v r=v r := by
  simp only [SourceLengthTemp,not_or] at h
  obtain ⟨h1,h2,h3⟩ := h
  simp [sourceLengthPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,
    Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]

theorem source_length_bank_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (hl : t b=marker)
    (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (hz : bankNumbers ws initZero=0)
    (hFit : sourceExpectedLength (bankNumbers ws)<2^ws.length) :
    let cap := b+1+128*ws.length
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin sourceLengthBank.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u cap=marker ∧
      bankNumbers zs totalCol=sourceExpectedLength (bankNumbers ws) ∧
      (∀ r,¬SourceLengthTemp r → bankNumbers zs r=bankNumbers ws r) ∧
      FirstExit sourceLengthBank.source x sourceLengthBank.exit
        (bankAt sourceLengthBank.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace sourceLengthBank.source x cap (bankAt sourceLengthBank.source.initial i b t) as := by
  obtain ⟨u,zs,as,p,hR,hLen,hL,hTop,hNum,hE,hB⟩ := bank_plan_first sourceLengthPlan x i b t ws hl hRows hr
    (source_length_plan_safe ws.length _ hz hFit)
  refine ⟨u,zs,as,p,hR,hLen,hL,hTop,?_,?_,hE,hB⟩
  · rw [hNum,source_length_plan_value _ hz]
  · exact fun r h => (congrFun hNum r).trans (source_length_plan_frame _ _ h)

end P13.Diagnostics.Indexed.PhysicalAdapter
