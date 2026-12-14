import P13.PhysicalCounting.FleischerJackJobRoute
import P13.PhysicalCounting.DiagnosticWidthBank

/-! Prepare matrix dimensions and reserved guards by actual bank
arithmetic. Three independent footer registers retain their counts
until the payload writer hands off to the footer. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open DiagnosticColumns
open P13.Diagnostics.Indexed.TransitionTape

abbrev fjFooterStates : Fin 128 := 114
abbrev fjFooterLabels : Fin 128 := 115
abbrev fjPayloadCount : Fin 128 := 116
abbrev fjStateSquare : Fin 128 := 117
abbrev fjSizePower : Fin 128 := 118
abbrev fjSizeScratch : Fin 128 := 119

def fjDimensionPlan : List BankInstruction :=
  [.copy initZero fjStateSquare,.mulAdd initN initN fjStateSquare,
   .copy fjStateSquare fjFooterStates,.inc fjFooterStates,
   .copy initZero fjResetLabel0,.mulAdd initM initN fjResetLabel0,
   .copy fjResetLabel0 fjResetLabel1,.inc fjResetLabel1,
   .copy fjResetLabel1 fjFooterLabels,.inc fjFooterLabels,
   .copy initN fjLastLayerCol,.dec fjLastLayerCol,
   .copy initZero fjDivOneCol,.inc fjDivOneCol]

def fjOutputBitLength : BitLengthColumns 128 :=
  ⟨initZero,fjStateSquare,fjOutWidthCol,fjSizePower,fjSizeScratch,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

def fjPayloadSizePlan : List BankInstruction :=
  [.copy initZero fjRowSpanCol,.mulAdd fjFooterLabels fjOutWidthCol fjRowSpanCol,
   .copy initZero fjPayloadCount,.mulAdd fjFooterStates fjRowSpanCol fjPayloadCount]

def fjDimensionBank :=
  (bankPlan fjDimensionPlan).thenDo
    ((bitLengthPhase fjOutputBitLength).thenDo (bankPlan fjPayloadSizePlan))

def FjDimensionTemp (k : Fin 128) : Prop :=
  k=fjStateSquare ∨ k=fjFooterStates ∨ k=fjResetLabel0 ∨ k=fjResetLabel1 ∨
  k=fjFooterLabels ∨ k=fjLastLayerCol ∨ k=fjDivOneCol ∨ k=fjOutWidthCol ∨
  k=fjSizePower ∨ k=fjSizeScratch ∨ k=fjRowSpanCol ∨ k=fjPayloadCount ∨ k=productScratch

theorem fj_width_square (n : ℕ) (hn : 0<n) : fjWidth n=Length.width (n*n) := by
  have hpos : 0<n*n := Nat.mul_pos hn hn
  unfold fjWidth fjStates tableBitWidth
  rw [Nat.add_sub_cancel]
  exact max_eq_right (by simp [Length.width,show n*n≠0 by omega])

theorem fj_dimensions_plan_safe (w : ℕ) (v : BankNumbers) (h0 : v initZero=0)
    (hn : 0<v initN) (hS : fjStates (v initN)<2^w) (hA : fjLabels (v initN) (v initM)<2^w) :
    bankPlanSafe w fjDimensionPlan v := by
  simp (disch := decide) [fjDimensionPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
    copyNumbers,productNumbers,h0,hn,fjStates,fjLabels] at hS hA ⊢
  have hw : w≠0 := by
    rintro rfl
    simp at hA
  repeat' first | exact hw | constructor | decide | omega


theorem fj_dimensions_plan_values (v : BankNumbers) (h0 : v initZero=0) :
    let u := bankPlanEffect fjDimensionPlan v
    u fjStateSquare=v initN*v initN ∧ u fjFooterStates=fjStates (v initN) ∧
    u fjResetLabel0=v initM*v initN ∧ u fjResetLabel1=v initM*v initN+1 ∧
    u fjFooterLabels=fjLabels (v initN) (v initM) ∧ u fjLastLayerCol=v initN-1 ∧ u fjDivOneCol=1 := by
  simp (disch := decide) [fjDimensionPlan,bankPlanEffect,BankInstruction.effect,
    copyNumbers,productNumbers,h0,fjStates,fjLabels]

theorem fj_dimensions_plan_frame (v : BankNumbers) (k : Fin 128)
    (hsq : k≠fjStateSquare) (hs : k≠fjFooterStates) (h0 : k≠fjResetLabel0) (h1 : k≠fjResetLabel1)
    (hl : k≠fjFooterLabels) (hk : k≠fjLastLayerCol) (ho : k≠fjDivOneCol) (hP : k≠productScratch) :
    bankPlanEffect fjDimensionPlan v k=v k := by
  simp [fjDimensionPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,
    Function.update_of_ne hsq,Function.update_of_ne hs,Function.update_of_ne h0,Function.update_of_ne h1,
    Function.update_of_ne hl,Function.update_of_ne hk,Function.update_of_ne ho,Function.update_of_ne hP]

theorem fj_payload_size_safe (w : ℕ) (v : BankNumbers) (h0 : v initZero=0)
    (hn : 0<v fjFooterStates)
    (hFit : v fjFooterStates*(v fjFooterLabels*v fjOutWidthCol)<2^w) :
    bankPlanSafe w fjPayloadSizePlan v := by
  have hRow := (Nat.le_mul_of_pos_left (v fjFooterLabels*v fjOutWidthCol) hn).trans_lt hFit
  simp (disch := decide) [fjPayloadSizePlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
    copyNumbers,productNumbers,h0,hRow,hFit]
  decide

theorem fj_payload_size_values (v : BankNumbers) (h0 : v initZero=0) :
    let u := bankPlanEffect fjPayloadSizePlan v
    u fjRowSpanCol=v fjFooterLabels*v fjOutWidthCol ∧
    u fjPayloadCount=v fjFooterStates*(v fjFooterLabels*v fjOutWidthCol) := by
  simp (disch := decide) [fjPayloadSizePlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,h0]

theorem fj_payload_size_frame (v : BankNumbers) (k : Fin 128)
    (hr : k≠fjRowSpanCol) (hp : k≠fjPayloadCount) (hs : k≠productScratch) :
    bankPlanEffect fjPayloadSizePlan v k=v k := by
  simp [fjPayloadSizePlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,
    Function.update_of_ne hr,Function.update_of_ne hp,Function.update_of_ne hs]

set_option maxHeartbeats 1100000 in
theorem fj_dimension_bank_first {N : ℕ} (x : Fin N→Bool) (i : Fin (N+2))
    (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (n m : ℕ) (hn : 0<n) (hN : bankNumbers ws initN=n) (hM : bankNumbers ws initM=m)
    (hZero : bankNumbers ws initZero=0)
    (hS : fjStates n<2^ws.length) (hA : fjLabels n m<2^ws.length)
    (hW : fjWidth n<ws.length) (hFit : fjBits n m<2^ws.length)
    (hl : t b=marker) (hRows : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker) :
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin fjDimensionBank.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers zs fjFooterStates=fjStates n ∧ bankNumbers zs fjFooterLabels=fjLabels n m ∧
      bankNumbers zs fjOutWidthCol=fjWidth n ∧ bankNumbers zs fjRowSpanCol=fjLabels n m*fjWidth n ∧
      bankNumbers zs fjPayloadCount=fjBits n m ∧ bankNumbers zs fjResetLabel0=m*n ∧
      bankNumbers zs fjResetLabel1=m*n+1 ∧ bankNumbers zs fjLastLayerCol=n-1 ∧
      bankNumbers zs fjDivOneCol=1 ∧ (∀ k,¬FjDimensionTemp k → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit fjDimensionBank.source x fjDimensionBank.exit
        (bankAt fjDimensionBank.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace fjDimensionBank.source x (b+1+128*ws.length)
        (bankAt fjDimensionBank.source.initial i b t) as := by
  let A := bankPlan fjDimensionPlan
  let B := bitLengthPhase fjOutputBitLength
  let C := bankPlan fjPayloadSizePlan
  obtain ⟨tA,wA,as,pA,hRowsA,hLenA,hLA,hRA,hNumsA,hEA,hBA⟩ :=
    bank_plan_first fjDimensionPlan x i b t ws hl hRows hr
      (fj_dimensions_plan_safe _ _ hZero (hN.symm ▸ hn) (hN.symm ▸ hS)
        (by rwa [hN,hM]))
  have hKeepA (k : Fin 128) (h1 : k≠fjStateSquare) (h2 : k≠fjFooterStates) (h3 : k≠fjResetLabel0)
      (h4 : k≠fjResetLabel1) (h5 : k≠fjFooterLabels) (h6 : k≠fjLastLayerCol) (h7 : k≠fjDivOneCol)
      (h8 : k≠productScratch) : bankNumbers wA k=bankNumbers ws k :=
    congrFun hNumsA k |>.trans (fj_dimensions_plan_frame _ _ h1 h2 h3 h4 h5 h6 h7 h8)
  obtain ⟨hSq,hStA,hReset0,hReset1,hAlA,hLast,hOne⟩ := fj_dimensions_plan_values (bankNumbers ws) hZero
  simp only [←hNumsA,hN,hM] at hSq hStA hReset0 hReset1 hAlA hLast hOne
  have hZA : bankNumbers wA initZero=0 :=
    (hKeepA _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hZero
  have hArgA : Length.width (bankNumbers wA fjOutputBitLength.arg)=fjWidth n := by
    change Length.width (bankNumbers wA fjStateSquare)=fjWidth n
    rw [hSq,fj_width_square n hn]
  obtain ⟨tB,wB,bs,pB,hRowsB,hLenB,hLB,hRB,hWidth,hKeepB,hEB,hBB⟩ :=
    bit_length_phase_frame fjOutputBitLength x i b tA wA hLA hRowsA (by rwa [hLenA]) hZA
      (by rwa [hArgA,hLenA])
  change bankNumbers wB fjOutWidthCol=_ at hWidth
  rw [hArgA] at hWidth
  have hZB := (hKeepB initZero (by decide) (by decide) (by decide)).trans hZA
  have hStB := (hKeepB fjFooterStates (by decide) (by decide) (by decide)).trans hStA
  have hAlB := (hKeepB fjFooterLabels (by decide) (by decide) (by decide)).trans hAlA
  obtain ⟨u,zs,cs,pC,hRowsC,hLenC,hLC,hRC,hNumsC,hEC,hBC⟩ :=
    bank_plan_first fjPayloadSizePlan x i b tB wB hLB hRowsB (by rwa [hLenB])
      (fj_payload_size_safe _ _ hZB (by rw [hStB]; unfold fjStates; omega)
        (by rw [hStB,hAlB,hWidth,hLenB,hLenA]; exact hFit))
  rw [hLenA] at hBB
  rw [hLenB,hLenA] at hBC hRC
  obtain ⟨hSpan,hPayload⟩ := fj_payload_size_values (bankNumbers wB) hZB
  simp only [←hNumsC,hStB,hAlB,hWidth] at hSpan hPayload
  have hKeepC (k : Fin 128) (h1 : k≠fjRowSpanCol) (h2 : k≠fjPayloadCount)
      (h3 : k≠productScratch) : bankNumbers zs k=bankNumbers wB k :=
    congrFun hNumsC k |>.trans (fj_payload_size_frame _ _ h1 h2 h3)
  have hJoin := linked_first_exit B.source C.source B.exit C.exit (fun _ => C.source.initial)
    x (0 : Fin 1) hEB hEC
  obtain ⟨hJoinB,_⟩ := hEB.chain_bounded B.source C.source B.exit (fun _ => C.source.initial)
    x (0 : Fin 1) hBB hBC
  have hAll := linked_first_exit A.source (B.thenDo C).source A.exit (B.thenDo C).exit
    (fun _ => (B.thenDo C).source.initial) x (0 : Fin 1) hEA hJoin
  obtain ⟨hAllB,_⟩ := hEA.chain_bounded A.source (B.thenDo C).source A.exit
    (fun _ => (B.thenDo C).source.initial) x (0 : Fin 1) hBA hJoinB
  refine ⟨u,zs,as++0::(bs++0::cs),rightPC (rightPC pC),hRowsC,(hLenC.trans hLenB).trans hLenA,hLC,hRC,
    (hKeepC _ (by decide) (by decide) (by decide)).trans hStB,
    (hKeepC _ (by decide) (by decide) (by decide)).trans hAlB,
    (hKeepC _ (by decide) (by decide) (by decide)).trans hWidth,hSpan,hPayload,?_,?_,?_,?_,?_,hAll,hAllB⟩
  · exact (hKeepC _ (by decide) (by decide) (by decide)).trans ((hKeepB _ (by decide) (by decide) (by decide)).trans hReset0)
  · exact (hKeepC _ (by decide) (by decide) (by decide)).trans ((hKeepB _ (by decide) (by decide) (by decide)).trans hReset1)
  · exact (hKeepC _ (by decide) (by decide) (by decide)).trans ((hKeepB _ (by decide) (by decide) (by decide)).trans hLast)
  · exact (hKeepC _ (by decide) (by decide) (by decide)).trans ((hKeepB _ (by decide) (by decide) (by decide)).trans hOne)
  · intro k hk
    simp only [FjDimensionTemp,not_or] at hk
    rcases hk with ⟨hsq,hs,h0,h1,ha,hl,ho,hw,hPow,hScratch,hStride,hNum,hP⟩
    exact (hKeepC k hStride hNum hP).trans ((hKeepB k hw hPow hScratch).trans
      (hKeepA k hsq hs h0 h1 ha hl ho hP))

end P13.Diagnostics.Indexed.PhysicalAdapter
