import P13.PhysicalCounting.FleischerJackPayloadIndex
import P13.PhysicalCounting.FleischerJackReadAddress
import P13.PhysicalSaturatedPredecessor

/-! Read the row and label components that the reduction job selector
uses, without losing the original row/label. Row zero is deliberately
allowed: the saturated predecessor avoids underflow, and later the
job selector tests the preserved row itself. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)
open DiagnosticColumns

abbrev fjStateLayerCol : Fin 128 := 109
abbrev fjLabelLayerCol : Fin 128 := 110

def fjStatePairSelect : Fin 5↪Fin 128 :=
  ⟨![initN,fjStateLayerCol,fjDivScratchCol,fjReadState,fjDivOneCol],by decide⟩

def fjLetterPairSelect : Fin 5↪Fin 128 :=
  ⟨![initN,fjLabelLayerCol,fjDivScratchCol,fjReadLetter,fjDivOneCol],by decide⟩

@[simp] theorem fjStatePair_0 : fjStatePairSelect 0=initN := rfl
@[simp] theorem fjStatePair_1 : fjStatePairSelect 1=fjStateLayerCol := rfl
@[simp] theorem fjStatePair_2 : fjStatePairSelect 2=fjDivScratchCol := rfl
@[simp] theorem fjStatePair_3 : fjStatePairSelect 3=fjReadState := rfl
@[simp] theorem fjStatePair_4 : fjStatePairSelect 4=fjDivOneCol := rfl
@[simp] theorem fjLetterPair_0 : fjLetterPairSelect 0=initN := rfl
@[simp] theorem fjLetterPair_1 : fjLetterPairSelect 1=fjLabelLayerCol := rfl
@[simp] theorem fjLetterPair_2 : fjLetterPairSelect 2=fjDivScratchCol := rfl
@[simp] theorem fjLetterPair_3 : fjLetterPairSelect 3=fjReadLetter := rfl
@[simp] theorem fjLetterPair_4 : fjLetterPairSelect 4=fjDivOneCol := rfl

def fjJobCopies : List (Fin 128×Fin 128) :=
  [(fjOutLabelCol,fjLabelLayerCol),(initZero,fjReadState),(initZero,fjReadLetter)]

def fjJobPredecessor := saturatedPredecessor initZero fjDivOneCol fjOutRowCol fjStateLayerCol
def fjJobDivisions := [fjStatePairSelect,fjLetterPairSelect]
def fjJobFieldPlan :=
  fjJobPredecessor.thenCall ((copyRoutine initZero fjJobCopies).thenCall (serialCalls (fjJobDivisions.map divCall)))

def FjJobTemp (k : Fin 128) : Prop :=
  k=fjStateLayerCol ∨ k=fjLabelLayerCol ∨ k=fjReadState ∨ k=fjReadLetter ∨ k=fjDivScratchCol

def fjJobDecoded (v : BankNumbers) := divValues fjLetterPairSelect (divValues fjStatePairSelect v)

def fjJobDivCost (width : ℕ) (v : BankNumbers) : ℕ :=
  divCost fjStatePairSelect width v+1+(divCost fjLetterPairSelect width (divValues fjStatePairSelect v)+1+0)

theorem fj_job_div_safe (width : ℕ) (v : BankNumbers) (hn : 0<v initN)
    (h1 : v fjDivOneCol=1) (hq : v fjReadState=0) (ha : v fjReadLetter=0)
    (hp : v fjStateLayerCol<2^width) (hL : v fjLabelLayerCol<2^width) :
    ValidDivisionSchedule fjDivScratchCol width fjJobDivisions v (fjJobDecoded v) (fjJobDivCost width v) := by
  have hp' : v fjStateLayerCol/v initN<2^width := (Nat.div_le_self _ _).trans_lt hp
  have hL' : v fjLabelLayerCol/v initN<2^width := (Nat.div_le_self _ _).trans_lt hL
  refine .cons rfl ?_ ?_ ?_ (.cons rfl ?_ ?_ ?_ .nil)
  · simpa only [fjStatePair_0] using hn
  · simpa only [fjStatePair_4] using h1
  · simpa only [fjStatePair_0,fjStatePair_1,fjStatePair_3,hq,zero_add] using hp'
  · simpa (disch := decide) [divValues] using hn
  · simpa (disch := decide) [divValues] using h1
  · simpa [divValues,ha,(by decide : fjReadLetter≠fjStateLayerCol),(by decide : fjReadLetter≠fjReadState),
      (by decide : fjLabelLayerCol≠fjStateLayerCol),(by decide : fjLabelLayerCol≠fjReadState),
      (by decide : initN≠fjStateLayerCol),(by decide : initN≠fjReadState)] using hL'

theorem fj_job_div_exact (v : BankNumbers) (hq : v fjReadState=0) (ha : v fjReadLetter=0) :
    fjJobDecoded v fjReadState=v fjStateLayerCol/v initN ∧
    fjJobDecoded v fjStateLayerCol=v fjStateLayerCol%v initN ∧
    fjJobDecoded v fjReadLetter=v fjLabelLayerCol/v initN ∧
    fjJobDecoded v fjLabelLayerCol=v fjLabelLayerCol%v initN := by
  simp [fjJobDecoded,divValues,hq,ha,(by decide : fjReadLetter≠fjStateLayerCol),(by decide : fjReadLetter≠fjReadState),
      (by decide : fjLabelLayerCol≠fjStateLayerCol),(by decide : fjLabelLayerCol≠fjReadState),
      (by decide : initN≠fjStateLayerCol),(by decide : initN≠fjReadState),
    (by decide : fjReadState≠fjLabelLayerCol),(by decide : fjReadState≠fjReadLetter),
    (by decide : fjStateLayerCol≠fjLabelLayerCol),(by decide : fjStateLayerCol≠fjReadLetter),
    (by decide : fjReadState≠fjStateLayerCol),(by decide : fjReadLetter≠fjLabelLayerCol)]

theorem fj_job_fields_first {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128)) (n p a : ℕ)
    (hn : 0<n) (hN : bankNumbers ws initN=n)
    (h0 : bankNumbers ws initZero=0) (h1 : bankNumbers ws fjDivOneCol=1)
    (hp : bankNumbers ws fjOutRowCol=p) (ha : bankNumbers ws fjOutLabelCol=a)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let W := 4*(128*ws.length)+3
    let debit := (3*W+2)+1+(3*W+1+((4*((p-1)/n)+2)*W+1+((4*(a/n)+2)*W+1+0)))
    ∃ u out, AlignedRun fjJobFieldPlan x i (b+1) (b+1+128*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      bankNumbers out fjReadState=(p-1)/n ∧ bankNumbers out fjStateLayerCol=(p-1)%n ∧
      bankNumbers out fjReadLetter=a/n ∧ bankNumbers out fjLabelLayerCol=a%n ∧
      (∀ k,¬FjJobTemp k → bankNumbers out k=bankNumbers ws k) ∧
      u b=marker ∧ u (b+1+128*ws.length)=marker := by
  obtain ⟨t₁,ys,hRun₁,hData₁,hLen₁,hPre,hKeep₁,hLeft₁,hRight₁⟩ :=
    saturated_predecessor_first initZero fjDivOneCol fjOutRowCol fjStateLayerCol
      (by decide) (by decide) x i b t ws h0 h1 hL hRows hR
  change value (column fjOutRowCol ws)=p at hp
  rw [hp] at hPre
  have hR₁ : t₁ (b+1+128*ys.length)=marker := hLen₁.symm ▸ hRight₁
  obtain ⟨t₂,hRun₂,hData₂,hLeft₂,hRight₂⟩ :=
    copy_routine_first initZero fjJobCopies x i b t₁ ys hLeft₁ hData₁ hR₁
  let zs := runCopies fjJobCopies ys
  let v := bankNumbers zs
  have hLen₂ : zs.length=ys.length := runCopies_length _ _
  have hLen : zs.length=ws.length := hLen₂.trans hLen₁
  have hKeep₂ (k : Fin 128) (hK : k≠fjLabelLayerCol) (hS : k≠fjReadState) (hA : k≠fjReadLetter) :
      column k zs=column k ys := by
    rw [show zs=runCopies fjJobCopies ys from rfl,runCopies_column]
    simp [copyOrigin,fjJobCopies,hK,hS,hA]
  have hVn : v initN=n := by
    change value (column initN zs)=n
    rw [hKeep₂ _ (by decide) (by decide) (by decide),hKeep₁ _ (by decide)]; exact hN
  have hV1 : v fjDivOneCol=1 := by
    change value (column fjDivOneCol zs)=1
    rw [hKeep₂ _ (by decide) (by decide) (by decide),hKeep₁ _ (by decide)]; exact h1
  have hVp : v fjStateLayerCol=p-1 := by
    change value (column fjStateLayerCol zs)=p-1
    rw [hKeep₂ _ (by decide) (by decide) (by decide)]; exact hPre
  have hCopy :
      column fjLabelLayerCol zs=column fjOutLabelCol ys ∧
      column fjReadState zs=column initZero ys ∧ column fjReadLetter zs=column initZero ys := by
    have hA : copyOrigin fjJobCopies fjLabelLayerCol=fjOutLabelCol := by decide
    have hQ : copyOrigin fjJobCopies fjReadState=initZero := by decide
    have hL : copyOrigin fjJobCopies fjReadLetter=initZero := by decide
    simp only [zs,runCopies_column,hA,hQ,hL,and_self]
  have hVa : v fjLabelLayerCol=a := by
    change value (column fjLabelLayerCol zs)=a
    rw [hCopy.1,hKeep₁ _ (by decide)]; exact ha
  have hVq : v fjReadState=0 := by
    change value (column fjReadState zs)=0
    rw [hCopy.2.1,hKeep₁ _ (by decide)]; exact h0
  have hVl : v fjReadLetter=0 := by
    change value (column fjReadLetter zs)=0
    rw [hCopy.2.2,hKeep₁ _ (by decide)]; exact h0
  have hR₂ : t₂ (b+1+128*ws.length)=marker := hLen₁ ▸ hRight₂
  obtain ⟨u,out,hRun₃,hData,hOutLen,hOut,hLeft,hRight⟩ :=
    physical_division_schedule fjDivScratchCol fjJobDivisions v (fjJobDecoded v)
      (fj_job_div_safe ws.length v (hVn.symm ▸ hn) hV1 hVq hVl
        (by simpa only [v,bankNumbers,hLen] using column_value_fits fjStateLayerCol zs)
        (by simpa only [v,bankNumbers,hLen] using column_value_fits fjLabelLayerCol zs))
      x i b t₂ zs hLen (fun _ _ => rfl) hLeft₂ hData₂ hR₂
  rw [hLen₁] at hRun₂
  have hc : fjJobDivCost ws.length v=
      (4*((p-1)/n)+2)*(4*(128*ws.length)+3)+1+((4*(a/n)+2)*(4*(128*ws.length)+3)+1+0) := by
    simp [fjJobDivCost,divCost,divValues,hVn,hVp,hVa,(by decide : fjReadLetter≠fjStateLayerCol),(by decide : fjReadLetter≠fjReadState),
      (by decide : fjLabelLayerCol≠fjStateLayerCol),(by decide : fjLabelLayerCol≠fjReadState),
      (by decide : initN≠fjStateLayerCol),(by decide : initN≠fjReadState)]
  rw [hc] at hRun₃
  obtain ⟨hQ,hK,hA,hB⟩ := fj_job_div_exact v hVq hVl
  rw [hVp,hVn] at hQ hK
  rw [hVa,hVn] at hA hB
  have hRun := hRun₁.then (hRun₂.then hRun₃)
  refine ⟨u,out,?_,hData,hOutLen,(hOut _ (by decide)).trans hQ,(hOut _ (by decide)).trans hK,
    (hOut _ (by decide)).trans hA,(hOut _ (by decide)).trans hB,?_,hLeft,hRight⟩
  · simpa only [fjJobFieldPlan,fjJobCopies,List.length_cons,List.length_nil] using hRun
  · intro k hk
    have hP : k≠fjStateLayerCol := fun e => hk (.inl e)
    have hA : k≠fjLabelLayerCol := fun e => hk (.inr (.inl e))
    have hS : k≠fjReadState := fun e => hk (.inr (.inr (.inl e)))
    have hT : k≠fjReadLetter := fun e => hk (.inr (.inr (.inr (.inl e))))
    have hX : k≠fjDivScratchCol := fun e => hk (.inr (.inr (.inr (.inr e))))
    have hDec : fjJobDecoded v k=v k := by simp [fjJobDecoded,divValues,hP,hA,hS,hT]
    have hStep : bankNumbers out k=fjJobDecoded v k := hOut k hX
    rw [hStep,hDec]
    change value (column k zs)=value (column k ws)
    rw [hKeep₂ k hA hS hT,hKeep₁ k hP]

end P13.Diagnostics.Indexed.PhysicalAdapter
