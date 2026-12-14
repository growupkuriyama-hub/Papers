import P13.PhysicalCounting.DiagnosticBankPlan

/-! Turn selected state and letter ordinals into the actual input-head
addresses consumed by the DFA reader. No transition or final-flag
value is consulted by the arithmetic. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)
open DiagnosticColumns

abbrev fjReadState : Fin 128 := 91
abbrev fjReadLetter : Fin 128 := 92
abbrev fjReadOne : Fin 128 := 93
abbrev fjReadIndex : Fin 128 := 94
abbrev fjReadPosition : Fin 128 := 95

inductive DfaRecord where
  | finalFlag
  | transition
  deriving DecidableEq

def dfaReadPlan : DfaRecord → List BankInstruction
  | .finalFlag =>
    [.copy initZero fjReadOne,.inc fjReadOne,.copy initZero fjReadIndex,
     .mulAdd initM initW fjReadIndex,.copy initZero fjReadPosition,
     .mulAdd initN fjReadIndex fjReadPosition,.mulAdd fjReadState fjReadOne fjReadPosition,
     .inc fjReadPosition]
  | .transition =>
    [.copy initZero fjReadOne,.inc fjReadOne,.copy initZero fjReadIndex,
     .mulAdd fjReadState initM fjReadIndex,.mulAdd fjReadLetter fjReadOne fjReadIndex,
     .copy initZero fjReadPosition,.mulAdd fjReadIndex initW fjReadPosition,.inc fjReadPosition]

def dfaReadPosition (mode : DfaRecord) (v : BankNumbers) : ℕ :=
  match mode with
  | .finalFlag => v initN*(v initM*v initW)+v fjReadState+1
  | .transition => (v fjReadState*v initM+v fjReadLetter)*v initW+1

def DfaReadTemp (k : Fin 128) : Prop :=
  k=fjReadOne ∨ k=fjReadIndex ∨ k=fjReadPosition ∨ k=productScratch

theorem dfa_read_plan_safe (mode : DfaRecord) (width : ℕ) (v : BankNumbers)
    (h0 : v initZero=0) (hn : 0<v initN) (hw : 0<v initW) (hFit : dfaReadPosition mode v<2^width) :
    bankPlanSafe width (dfaReadPlan mode) v := by
  have hWidth : 1<2^width := by
    cases mode <;> simp only [dfaReadPosition] at hFit <;> omega
  cases mode with
  | finalFlag =>
    have hIdx : v initM*v initW<2^width :=
      (Nat.le_mul_of_pos_left _ hn).trans_lt (by simp only [dfaReadPosition] at hFit; omega)
    simp (disch := decide) [dfaReadPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
      copyNumbers,productNumbers,h0,hWidth,hIdx]
    simp only [dfaReadPosition] at hFit
    exact ⟨⟨by decide,by decide,by decide,by decide⟩,
      ⟨⟨by decide,by decide,by decide,by decide⟩,by omega⟩,
      ⟨⟨by decide,by decide,by decide,by decide⟩,by omega⟩,hFit⟩
  | transition =>
    have hIdx : v fjReadState*v initM+v fjReadLetter<2^width :=
      (Nat.le_mul_of_pos_right _ hw).trans_lt (by simp only [dfaReadPosition] at hFit; omega)
    simp (disch := decide) [dfaReadPlan,bankPlanSafe,BankInstruction.safe,BankInstruction.effect,
      copyNumbers,productNumbers,h0,hWidth,hIdx]
    simp only [dfaReadPosition] at hFit
    exact ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by omega⟩,
      ⟨by decide,by decide,by decide,by decide⟩,
      ⟨⟨by decide,by decide,by decide,by decide⟩,by omega⟩,hFit⟩

theorem dfa_read_plan_position (mode : DfaRecord) (v : BankNumbers) (h0 : v initZero=0) :
    bankPlanEffect (dfaReadPlan mode) v fjReadPosition=dfaReadPosition mode v := by
  cases mode <;>
    simp (disch := decide) [dfaReadPlan,dfaReadPosition,bankPlanEffect,BankInstruction.effect,copyNumbers,
      productNumbers,h0]

theorem dfa_read_plan_frame (mode : DfaRecord) (v : BankNumbers) (k : Fin 128)
    (hk : ¬DfaReadTemp k) : bankPlanEffect (dfaReadPlan mode) v k=v k := by
  have h1 : k≠fjReadOne := fun h => hk (.inl h)
  have h2 : k≠fjReadIndex := fun h => hk (.inr (.inl h))
  have h3 : k≠fjReadPosition := fun h => hk (.inr (.inr (.inl h)))
  have h4 : k≠productScratch := fun h => hk (.inr (.inr (.inr h)))
  cases mode <;>
    simp [dfaReadPlan,bankPlanEffect,BankInstruction.effect,copyNumbers,productNumbers,
      Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3,Function.update_of_ne h4]

theorem dfa_read_position_first (mode : DfaRecord) {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (hl : t b=marker) (hData : Rows t (b+1) ws) (hr : t (b+1+128*ws.length)=marker)
    (h0 : bankNumbers ws initZero=0) (hn : 0<bankNumbers ws initN) (hw : 0<bankNumbers ws initW)
    (hFit : dfaReadPosition mode (bankNumbers ws)<2^ws.length) :
    let P := bankPlan (dfaReadPlan mode)
    ∃ (u : ℕ→Symbol) (zs : List (Row 128)) (as : List (Fin 1)) (p : Fin P.controls),
      Rows u (b+1) zs ∧ zs.length=ws.length ∧ u b=marker ∧ u (b+1+128*ws.length)=marker ∧
      bankNumbers zs fjReadPosition=dfaReadPosition mode (bankNumbers ws) ∧
      (∀ k,¬DfaReadTemp k → bankNumbers zs k=bankNumbers ws k) ∧
      FirstExit P.source x P.exit (bankAt P.source.initial i b t) as (bankAt p i b u) ∧
      BoundedTrace P.source x (b+1+128*ws.length) (bankAt P.source.initial i b t) as := by
  obtain ⟨u,zs,as,p,hRows,hLen,hL,hR,hNums,hE,hB⟩ :=
    bank_plan_first (dfaReadPlan mode) x i b t ws hl hData hr
      (dfa_read_plan_safe mode _ _ h0 hn hw hFit)
  exact ⟨u,zs,as,p,hRows,hLen,hL,hR,(by rw [hNums]; exact dfa_read_plan_position mode _ h0),
    (fun k hk => by rw [hNums]; exact dfa_read_plan_frame mode _ k hk),hE,hB⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
