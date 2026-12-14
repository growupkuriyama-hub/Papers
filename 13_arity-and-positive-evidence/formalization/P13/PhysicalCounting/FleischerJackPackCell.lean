import P13.PhysicalCounting.DiagnosticBankPlan
import P13.PhysicalCounting.FleischerJackSourceInit

/-! Actual fixed bank programs for materializing the selected reduction
cell. The branch selector and source transition reader are separate
callers; no table of output cells is stored. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev fjNextStateColumn : Fin 128 := 99
abbrev fjNextLayerColumn : Fin 128 := 100
abbrev fjCellColumn : Fin 128 := 101

inductive FjCellCase where
  | dead
  | reset
  | advance
  deriving DecidableEq

def fjCellPlan : FjCellCase→List BankInstruction
  | .dead => [.copy initZero fjCellColumn]
  | .reset => [.copy initZero fjCellColumn,.mulAdd initN initStartState fjCellColumn,.inc fjCellColumn]
  | .advance =>
    [.copy fjNextLayerColumn fjCellColumn,.mulAdd initN fjNextStateColumn fjCellColumn,.inc fjCellColumn]

def fjCellResult (c : FjCellCase) (v : BankNumbers) : ℕ :=
  match c with
  | .dead => 0
  | .reset => v initN*v initStartState+1
  | .advance => v fjNextLayerColumn+v initN*v fjNextStateColumn+1

theorem fj_cell_plan_safe (c : FjCellCase) (width : ℕ) (v : BankNumbers)
    (h0 : v initZero=0) (hv : fjCellResult c v<2^width) :
    bankPlanSafe width (fjCellPlan c) v := by
  cases c <;>
    simp (disch := decide) [fjCellPlan,fjCellResult,bankPlanSafe,BankInstruction.safe,
      BankInstruction.effect,copyNumbers,productNumbers,h0] at hv ⊢
  all_goals exact ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by omega⟩,hv⟩

theorem fj_cell_plan_value (c : FjCellCase) (v : BankNumbers) (h0 : v initZero=0) :
    bankPlanEffect (fjCellPlan c) v fjCellColumn=fjCellResult c v := by
  cases c <;> simp (disch := decide) [fjCellPlan,fjCellResult,bankPlanEffect,BankInstruction.effect,
    copyNumbers,productNumbers,h0]

theorem fj_cell_plan_frame (c : FjCellCase) (v : BankNumbers) (k : Fin 128)
    (hc : k≠fjCellColumn) (hs : k≠productScratch) : bankPlanEffect (fjCellPlan c) v k=v k := by
  cases c <;> simp [fjCellPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,
    Function.update_of_ne hc,Function.update_of_ne hs]

theorem physical_fj_pack_cell_first (c : FjCellCase) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hL : t b=marker) (hw : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker)
    (h0 : bankNumbers ws initZero=0) (hv : fjCellResult c (bankNumbers ws)<2^ws.length) :
    let P := bankPlan (fjCellPlan c)
    ∃ (u : ℕ→Symbol) (out : List (Row 128)) (as : List (Fin 1)) (p : Fin P.controls),
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjCellColumn=fjCellResult c (bankNumbers ws) ∧
      (∀ k,k≠fjCellColumn → k≠productScratch → bankNumbers out k=bankNumbers ws k) ∧
      FirstExit P.source x P.exit (bankAt P.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace P.source x (b+1+128*ws.length) (bankAt P.source.initial i b t) as := by
  obtain ⟨u,out,as,p,hData,hLen,hLeft,hRight,hNums,hFirst,hSpace⟩ :=
    bank_plan_first (fjCellPlan c) x i b t ws hL hw hR (fj_cell_plan_safe c _ _ h0 hv)
  refine ⟨u,out,as,p,hData,hLen,hLeft,hRight,?_,?_,hFirst,hSpace⟩
  · rw [hNums]; exact fj_cell_plan_value c _ h0
  · rw [hNums]; exact fj_cell_plan_frame c _

end P13.Diagnostics.Indexed.PhysicalAdapter
