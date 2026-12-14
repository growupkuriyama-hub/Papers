import P13.PhysicalDivBankFirst
import P13.PhysicalSerial

/-! A sequence of real mixed-radix digit extractions on a wide
bank. Each step preserves every numerical register except the
two results and a designated scratch column. The scratch column
can be reused by all calls, with no assumption on its value. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def divCall {C : ℕ} (e : Fin 5↪Fin C) : AlignedRoutine :=
  ⟨5*Wide.size C,drive (liftDriver e divDriver),nodeExit divDone⟩

def divValues {C : ℕ} (e : Fin 5↪Fin C) (vals : Fin C→ℕ) : Fin C→ℕ := fun p =>
  if p=e 1 then vals (e 1)%vals (e 0)
  else if p=e 3 then vals (e 3)+vals (e 1)/vals (e 0)
  else vals p

def divCost {C : ℕ} (e : Fin 5↪Fin C) (width : ℕ) (vals : Fin C→ℕ) : ℕ :=
  (4*(vals (e 1)/vals (e 0))+2)*(4*(C*width)+3)

def followsBoard {C : ℕ} (scratch : Fin C) (vals : Fin C→ℕ) (ws : List (Row C)) : Prop :=
  ∀ p, p≠scratch → value (column p ws)=vals p

theorem division_call_first {C n : ℕ} (e : Fin 5↪Fin C) (vals : Fin C→ℕ) (x : Fin n→Bool)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (h : followsBoard (e 2) vals ws)
    (hD : 0<vals (e 0)) (hOne : vals (e 4)=1)
    (hFit : vals (e 3)+vals (e 1)/vals (e 0)<2^ws.length)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*ws.length)=marker) :
    ∃ u out, AlignedRun (divCall e) x i (b+1) (b+1+C*ws.length) (divCost e ws.length vals) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ followsBoard (e 2) (divValues e vals) out ∧
      u b=marker ∧ u (b+1+C*ws.length)=marker := by
  have h0 := h (e 0) (fun hh => (by decide : (0 : Fin 5)≠2) (e.injective hh))
  have h1 := h (e 1) (fun hh => (by decide : (1 : Fin 5)≠2) (e.injective hh))
  have h3 := h (e 3) (fun hh => (by decide : (3 : Fin 5)≠2) (e.injective hh))
  have h4 := h (e 4) (fun hh => (by decide : (4 : Fin 5)≠2) (e.injective hh))
  obtain ⟨as,u,out,hT,hS,hE,hR,hL,hRem,hQuot,hD',hOne',hRest,hLeft,hRight⟩ :=
    bank_division_first e x i b t ws (h0.symm ▸ hD) (h4.trans hOne)
      (by rw [h0,h1,h3]; exact hFit) hl hw hr
  change as.length≤(4*(value (column (e 1) ws)/value (column (e 0) ws))+2)*(4*(C*ws.length)+3) at hT
  change value (column (e 1) out)=value (column (e 1) ws)%value (column (e 0) ws) at hRem
  change value (column (e 3) out)=value (column (e 3) ws)+value (column (e 1) ws)/value (column (e 0) ws) at hQuot
  rw [h0,h1] at hT hRem
  rw [h0,h1,h3] at hQuot
  let pc := drivePC (C:=C) (4 : Fin 5)
    ((liftDriver e divDriver).cmd 4 |>.macro (c:=1) |>.initial)
  have hStart : driveStart (liftDriver e divDriver) 0 i (b+1) t=
      alignedAt (divCall e).code.initial i (b+1) t := rfl
  have hEnd : driveStart (liftDriver e divDriver) 4 i (b+1) u=alignedAt pc i (b+1) u := rfl
  refine ⟨u,out,⟨⟨pc,as,hT,?_ ,?_⟩⟩,hR,hL,?_,hLeft,hRight⟩
  · rwa [←hStart]
  · rwa [←hStart,←hEnd]
  · intro p hp
    by_cases he : p=e 1
    · subst p
      simpa only [divValues,if_true] using hRem
    · by_cases hf : p=e 3
      · subst p
        simpa only [divValues,if_neg he,if_true] using hQuot
      simp only [divValues,if_neg he,if_neg hf]
      have hKeep : column p out=column p ws := by
        by_cases hy : p∈Set.range e
        · obtain ⟨k,rfl⟩ := hy
          have hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
          rcases hk with rfl|rfl|rfl|rfl|rfl
          · exact hD'
          · exact (he rfl).elim
          · exact (hp rfl).elim
          · exact (hf rfl).elim
          · exact hOne'
        · exact hRest p hy
      exact (congrArg value hKeep).trans (h p hp)

inductive ValidDivisionSchedule {C : ℕ} (scratch : Fin C) (width : ℕ) :
    List (Fin 5↪Fin C)→(Fin C→ℕ)→(Fin C→ℕ)→ℕ→Prop
  | nil {vals} : ValidDivisionSchedule scratch width [] vals vals 0
  | cons {e es vals final cost} : e 2=scratch→
      0<vals (e 0)→vals (e 4)=1→vals (e 3)+vals (e 1)/vals (e 0)<2^width→
      ValidDivisionSchedule scratch width es (divValues e vals) final cost→
      ValidDivisionSchedule scratch width (e::es) vals final (divCost e width vals+1+cost)

theorem physical_division_schedule {C n width cost : ℕ} (scratch : Fin C)
    (steps : List (Fin 5↪Fin C)) (vals final : Fin C→ℕ)
    (h : ValidDivisionSchedule scratch width steps vals final cost)
    (x : Fin n→Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (hL : ws.length=width) (hData : followsBoard scratch vals ws)
    (hl : t b=marker) (hw : Rows t (b+1) ws) (hr : t (b+1+C*width)=marker) :
    ∃ u out, AlignedRun (serialCalls (steps.map divCall)) x i (b+1) (b+1+C*width) cost t u ∧
      Rows u (b+1) out ∧ out.length=width ∧ followsBoard scratch final out ∧
      u b=marker ∧ u (b+1+C*width)=marker := by
  induction h generalizing t ws with
  | nil => exact ⟨t,ws,aligned_skip x i _ _ (by omega) t,hw,hL,hData,hl,hr⟩
  | @cons e es vals final cost hScratch hD hOne hFit _ ih =>
    obtain ⟨u,out,hRun,hRows,hN,hVals,hLeft,hRight⟩ :=
      division_call_first e vals x i b t ws (hScratch.symm ▸ hData) hD hOne (hL.symm ▸ hFit)
        hl hw (hL.symm ▸ hr)
    rw [hL] at hRun hN hRight
    rw [hScratch] at hVals
    obtain ⟨v,next,hTail,hRs,hNs,hVs,hLs,hRr⟩ := ih u out hN hVals hLeft hRows hRight
    exact ⟨v,next,hRun.then hTail,hRs,hNs,hVs,hLs,hRr⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
