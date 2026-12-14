import P13.PhysicalCounting.ReachabilityGraphRead
import P13.PhysicalCounting.FleischerJackDimensions

/-! Exact dimensions of the canonical DFA emitted for a graph.
The input cell uses one bit; the output cell uses the binary width
of the new sink state. All counts fit the original logarithmic bank. -/
namespace P13.Diagnostics.ReachabilityDFA
open P11.Complexity.WorkTape P11.FixedTyping.LabelledGraph
open P13.Diagnostics.Indexed.PhysicalAdapter P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

def graphDfaWidth (n : ℕ) : ℕ := tableBitWidth (n+1)
def graphDfaRows (n : ℕ) : ℕ := n*graphDfaWidth n
def graphDfaCells (n : ℕ) : ℕ := (n+1)*graphDfaRows n
def graphDfaBits (n : ℕ) : ℕ := graphDfaCells n+(n+1)

abbrev graphTransitionCount : Fin 128 := 109

def graphOutputBitLength : BitLengthColumns 128 :=
  ⟨initZero,initN,fjOutWidthCol,fjSizePower,fjSizeScratch,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

def graphDimensionPlan : List BankInstruction :=
  [.copy initN fjFooterStates,.inc fjFooterStates,
   .copy initN fjFooterLabels,.copy initZero fjDivOneCol,.inc fjDivOneCol,
   .copy initZero fjRowSpanCol,.mulAdd fjFooterLabels fjOutWidthCol fjRowSpanCol,
   .copy initZero graphTransitionCount,.mulAdd fjFooterStates fjRowSpanCol graphTransitionCount,
   .copy graphTransitionCount fjPayloadCount,.mulAdd fjFooterStates fjDivOneCol fjPayloadCount]

def graphDimensionBank := (bitLengthPhase graphOutputBitLength).thenDo (bankPlan graphDimensionPlan)

def GraphDimensionTemp (k : Fin 128) : Prop :=
  k=fjOutWidthCol ∨ k=fjSizePower ∨ k=fjSizeScratch ∨ k=fjFooterStates ∨ k=fjFooterLabels ∨
  k=fjDivOneCol ∨ k=fjRowSpanCol ∨ k=graphTransitionCount ∨ k=fjPayloadCount ∨ k=productScratch

instance (k : Fin 128) : Decidable (GraphDimensionTemp k) := by unfold GraphDimensionTemp; infer_instance

theorem graph_dfa_width_eq (n : ℕ) (hn : 0<n) : graphDfaWidth n=Length.width n := by
  unfold graphDfaWidth tableBitWidth
  rw [Nat.add_sub_cancel]
  exact max_eq_right (by simp [Length.width,show n≠0 by omega])

theorem graph_dimension_plan_safe (w : ℕ) (v : BankNumbers) (h0 : v initZero=0)
    (hn : 0<v initN)
    (hWidth : v fjOutWidthCol=graphDfaWidth (v initN))
    (hSize : graphDfaBits (v initN)<2^w) :
    bankPlanSafe w graphDimensionPlan v := by
  let n := v initN
  have hp : 0<graphDfaWidth n := by unfold graphDfaWidth tableBitWidth; omega
  have hd : 0<graphDfaRows n := Nat.mul_pos hn hp
  have hRow : graphDfaRows n≤graphDfaCells n := Nat.le_mul_of_pos_left _ (by omega)
  have hCells : graphDfaCells n<2^w := (Nat.le_add_right ..).trans_lt hSize
  have hRow' := hRow.trans_lt hCells
  have hStates : n+1<2^w := (Nat.le_add_left ..).trans_lt hSize
  have hw : 1<2^w := (show 1≤n+1 by omega).trans_lt hStates
  simp (disch := decide) [graphDimensionPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
    copyNumbers,productNumbers,h0,hWidth]
  have hWne : w≠0 := by intro e; simp [e] at hw
  simp only [n,graphDfaRows,graphDfaCells,graphDfaBits] at hStates hRow' hCells hSize
  repeat' first | assumption | constructor | decide

theorem graph_dimension_plan_values (v : BankNumbers) (h0 : v initZero=0)
    (hWidth : v fjOutWidthCol=graphDfaWidth (v initN)) :
    let u := bankPlanEffect graphDimensionPlan v
    u fjFooterStates=v initN+1 ∧ u fjFooterLabels=v initN ∧ u fjDivOneCol=1 ∧
    u fjRowSpanCol=graphDfaRows (v initN) ∧ u graphTransitionCount=graphDfaCells (v initN) ∧
    u fjPayloadCount=graphDfaBits (v initN) := by
  simp (disch := decide) [graphDimensionPlan,bankPlanEffect,BankInstruction.effect,
    copyNumbers,productNumbers,h0,hWidth,graphDfaRows,graphDfaCells,graphDfaBits]

theorem graph_dimension_plan_frame (v : BankNumbers) (k : Fin 128) (hk : ¬GraphDimensionTemp k) :
    bankPlanEffect graphDimensionPlan v k=v k := by
  simp only [GraphDimensionTemp,not_or] at hk
  rcases hk with ⟨_,_,_,hs,ha,ho,hr,ht,hn,hp⟩
  simp [graphDimensionPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,
    Function.update_of_ne hs,Function.update_of_ne ha,Function.update_of_ne ho,
    Function.update_of_ne hr,Function.update_of_ne ht,Function.update_of_ne hn,Function.update_of_ne hp]

theorem graph_output_fit (n N : ℕ) (hn : 0<n) (h : n≤N) :
    graphDfaWidth n<diagnosticRegisterWidth (Length.width N) ∧
    graphDfaBits n<2^(diagnosticRegisterWidth (Length.width N)) := by
  let ell := Length.width N
  have hN : N+1≤2^ell := Length.fits_width N
  have hw : graphDfaWidth n≤n+1 := table_bit_width_le (by omega)
  have hV : n+1≤2^ell := (Nat.add_le_add_right h 1).trans hN
  have hd : graphDfaRows n≤2^(ell+ell) := by
    rw [pow_add]
    exact Nat.mul_le_mul (n.le_succ.trans hV) (hw.trans hV)
  have hc : graphDfaCells n≤2^(ell+(ell+ell)) := by
    rw [pow_add]
    exact Nat.mul_le_mul hV hd
  have hp : n+1≤2^(ell+(ell+ell)) := hV.trans (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · rw [graph_dfa_width_eq n hn]
    have he : Length.width n≤ell := Length.width_min (h.trans_lt (Length.fits_width N))
    unfold diagnosticRegisterWidth
    omega
  · have hm : graphDfaBits n≤2^(ell+(ell+ell)+1) := by
      rw [graphDfaBits,pow_succ]
      omega
    exact hm.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold diagnosticRegisterWidth; omega))

set_option maxHeartbeats 2000000 in
/-- Compute state count, alphabet count, output width, row stride,
the separate transition stop and the overall payload stop.
The loader's input registers and the output ordinal survive. -/
theorem graph_dimension_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ)
    (t : ℕ→Symbol) (ws : List (Row 128)) (n : ℕ) (hn : 0<n)
    (hN : bankNumbers ws initN=n) (hZero : bankNumbers ws initZero=0)
    (hW : graphDfaWidth n<ws.length) (hFit : graphDfaBits n<2^ws.length)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    ∃ (u : ℕ→Symbol) (out : List (Row 128)) (as : List (Fin 1)) (p : Fin graphDimensionBank.controls),
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers out fjFooterStates=n+1 ∧ bankNumbers out fjFooterLabels=n ∧
      bankNumbers out fjOutWidthCol=graphDfaWidth n ∧ bankNumbers out fjDivOneCol=1 ∧
      bankNumbers out fjRowSpanCol=graphDfaRows n ∧ bankNumbers out graphTransitionCount=graphDfaCells n ∧
      bankNumbers out fjPayloadCount=graphDfaBits n ∧
      (∀ k,¬GraphDimensionTemp k → bankNumbers out k=bankNumbers ws k) ∧
      FirstExit graphDimensionBank.source x graphDimensionBank.exit
        (bankAt graphDimensionBank.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace graphDimensionBank.source x (b+1+128*ws.length)
        (bankAt graphDimensionBank.source.initial i b t) as := by
  let A := bitLengthPhase graphOutputBitLength
  let B := bankPlan graphDimensionPlan
  have hInputWidth : Length.width (bankNumbers ws graphOutputBitLength.arg)<ws.length := by
    change Length.width (bankNumbers ws initN)<ws.length
    rwa [hN,←graph_dfa_width_eq n hn]
  obtain ⟨tA,wA,as,pA,hRowsA,hLenA,hLA,hRA,hWidth,hKeepA,hEA,hBA⟩ :=
    bit_length_phase_frame graphOutputBitLength x i b t ws hL hRows hR hZero hInputWidth
  change bankNumbers wA fjOutWidthCol=Length.width (bankNumbers ws initN) at hWidth
  rw [hN,←graph_dfa_width_eq n hn] at hWidth
  have hZA := (hKeepA initZero (by decide) (by decide) (by decide)).trans hZero
  have hNA := (hKeepA initN (by decide) (by decide) (by decide)).trans hN
  obtain ⟨u,out,bs,pB,hRowsB,hLenB,hLB,hRB,hNums,hEB,hBB⟩ :=
    bank_plan_first graphDimensionPlan x i b tA wA hLA hRowsA (by rwa [hLenA])
      (graph_dimension_plan_safe _ _ hZA (hNA.symm ▸ hn) (by rwa [hNA]) (by rwa [hNA,hLenA]))
  rw [hLenA] at hBB hRB
  obtain ⟨hStates,hLabels,hOne,hStride,hCells,hBits⟩ :=
    graph_dimension_plan_values (bankNumbers wA) hZA (by rwa [hNA])
  simp only [←hNums,hNA] at hStates hLabels hOne hStride hCells hBits
  have hWidth' : bankNumbers out fjOutWidthCol=graphDfaWidth n := by
    rw [hNums]
    simpa [graphDimensionPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers] using hWidth
  have hE := linked_first_exit A.source B.source A.exit B.exit (fun _ => B.source.initial)
    x (0 : Fin 1) hEA hEB
  obtain ⟨hB,_⟩ := hEA.chain_bounded A.source B.source A.exit (fun _ => B.source.initial) x (0 : Fin 1) hBA hBB
  refine ⟨u,out,_,rightPC pB,hRowsB,hLenB.trans hLenA,hLB,hRB,
    hStates,hLabels,hWidth',hOne,hStride,hCells,hBits,?_,hE,hB⟩
  intro k hk
  rw [hNums,graph_dimension_plan_frame _ k hk]
  exact hKeepA k (fun h => hk (.inl h)) (fun h => hk (.inr (.inl h))) (fun h => hk (.inr (.inr (.inl h))))

end P13.Diagnostics.ReachabilityDFA
