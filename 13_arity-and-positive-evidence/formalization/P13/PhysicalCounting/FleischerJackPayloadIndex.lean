import P13.PhysicalDivisionSchedule
import P13.PhysicalCounting.FleischerJackNumericOutput

/-! Decode an actual output-bit ordinal by two consecutive physical
divisions. The running ordinal is supplied in a scratch copy; the
caller can keep the enumeration's persistent counter elsewhere. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker value_lt)
open DiagnosticColumns

abbrev fjRowSpanCol : Fin 128 := 102
abbrev fjOutWidthCol : Fin 128 := 103
abbrev fjBitRemainderCol : Fin 128 := 104
abbrev fjOutRowCol : Fin 128 := 105
abbrev fjOutLabelCol : Fin 128 := 106
abbrev fjDivScratchCol : Fin 128 := 107
abbrev fjDivOneCol : Fin 128 := 108

def fjRowDivSelect : Fin 5↪Fin 128 :=
  ⟨![fjRowSpanCol,fjBitRemainderCol,fjDivScratchCol,fjOutRowCol,fjDivOneCol],by decide⟩

def fjLabelDivSelect : Fin 5↪Fin 128 :=
  ⟨![fjOutWidthCol,fjBitRemainderCol,fjDivScratchCol,fjOutLabelCol,fjDivOneCol],by decide⟩

-- Normalize just the seven projections before using numeric register equalities.
@[simp] theorem fjRowDiv_0 : fjRowDivSelect 0=fjRowSpanCol := rfl
@[simp] theorem fjRowDiv_1 : fjRowDivSelect 1=fjBitRemainderCol := rfl
@[simp] theorem fjRowDiv_2 : fjRowDivSelect 2=fjDivScratchCol := rfl
@[simp] theorem fjRowDiv_3 : fjRowDivSelect 3=fjOutRowCol := rfl
@[simp] theorem fjRowDiv_4 : fjRowDivSelect 4=fjDivOneCol := rfl
@[simp] theorem fjLabelDiv_0 : fjLabelDivSelect 0=fjOutWidthCol := rfl
@[simp] theorem fjLabelDiv_1 : fjLabelDivSelect 1=fjBitRemainderCol := rfl
@[simp] theorem fjLabelDiv_2 : fjLabelDivSelect 2=fjDivScratchCol := rfl
@[simp] theorem fjLabelDiv_3 : fjLabelDivSelect 3=fjOutLabelCol := rfl
@[simp] theorem fjLabelDiv_4 : fjLabelDivSelect 4=fjDivOneCol := rfl

def fjPayloadDivisions := [fjRowDivSelect,fjLabelDivSelect]
def fjPayloadDecode := serialCalls (fjPayloadDivisions.map divCall)
def fjPayloadDecoded (v : BankNumbers) := divValues fjLabelDivSelect (divValues fjRowDivSelect v)

def fjPayloadDecodeCost (width : ℕ) (v : BankNumbers) : ℕ :=
  divCost fjRowDivSelect width v + 1 +
    (divCost fjLabelDivSelect width (divValues fjRowDivSelect v)+1+0)

theorem fj_payload_plan_safe (width : ℕ) (v : BankNumbers)
    (hR : 0<v fjRowSpanCol) (hW : 0<v fjOutWidthCol) (h1 : v fjDivOneCol=1)
    (hRow : v fjOutRowCol=0) (hLabel : v fjOutLabelCol=0)
    (hFit : v fjBitRemainderCol<2^width) :
    ValidDivisionSchedule fjDivScratchCol width fjPayloadDivisions v (fjPayloadDecoded v)
      (fjPayloadDecodeCost width v) := by
  have hA : v fjBitRemainderCol/v fjRowSpanCol<2^width := (Nat.div_le_self _ _).trans_lt hFit
  have hB : (v fjBitRemainderCol%v fjRowSpanCol)/v fjOutWidthCol<2^width :=
    ((Nat.div_le_self _ _).trans (Nat.mod_le _ _)).trans_lt hFit
  refine .cons rfl ?_ ?_ ?_ (.cons rfl ?_ ?_ ?_ .nil)
  · simpa only [fjRowDiv_0] using hR
  · simpa only [fjRowDiv_4] using h1
  · simpa only [fjRowDiv_0,fjRowDiv_1,fjRowDiv_3,hRow,zero_add] using hA
  · simpa (disch := decide) [divValues] using hW
  · simpa (disch := decide) [divValues] using h1
  · simpa [divValues,hLabel,
      (by decide : fjOutLabelCol≠fjBitRemainderCol),(by decide : fjOutLabelCol≠fjOutRowCol),
      (by decide : fjOutWidthCol≠fjBitRemainderCol),(by decide : fjOutWidthCol≠fjOutRowCol)] using hB

theorem fj_payload_decoded_exact (v : BankNumbers) (hRow : v fjOutRowCol=0)
    (hLabel : v fjOutLabelCol=0) :
    fjPayloadDecoded v fjOutRowCol=v fjBitRemainderCol/v fjRowSpanCol ∧
    fjPayloadDecoded v fjOutLabelCol=(v fjBitRemainderCol%v fjRowSpanCol)/v fjOutWidthCol ∧
    fjPayloadDecoded v fjBitRemainderCol=(v fjBitRemainderCol%v fjRowSpanCol)%v fjOutWidthCol := by
  simp [fjPayloadDecoded,divValues,hRow,hLabel,
    (by decide : fjOutLabelCol≠fjBitRemainderCol),(by decide : fjOutLabelCol≠fjOutRowCol),
    (by decide : fjOutWidthCol≠fjBitRemainderCol),(by decide : fjOutWidthCol≠fjOutRowCol),
    (by decide : fjOutRowCol≠fjBitRemainderCol),(by decide : fjOutRowCol≠fjOutLabelCol)]

theorem fj_payload_decoded_frame (v : BankNumbers) (k : Fin 128)
    (hr : k≠fjBitRemainderCol) (hp : k≠fjOutRowCol) (ha : k≠fjOutLabelCol) :
    fjPayloadDecoded v k=v k := by
  simp [fjPayloadDecoded,divValues,hr,hp,ha]

theorem physical_fj_payload_index_first {N : ℕ} (x : Fin N→Bool)
    (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row 128))
    (n m idx : ℕ) (hIdx : idx<fjBits n m)
    (hSpan : bankNumbers ws fjRowSpanCol=fjLabels n m*fjWidth n)
    (hW : bankNumbers ws fjOutWidthCol=fjWidth n)
    (hVal : bankNumbers ws fjBitRemainderCol=idx)
    (h1 : bankNumbers ws fjDivOneCol=1)
    (hRow : bankNumbers ws fjOutRowCol=0) (hLabel : bankNumbers ws fjOutLabelCol=0)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+128*ws.length)=marker) :
    let v := bankNumbers ws
    let d := fjLabels n m*fjWidth n
    ∃ u out, AlignedRun fjPayloadDecode x i (b+1) (b+1+128*ws.length)
      (fjPayloadDecodeCost ws.length v) t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧
      bankNumbers out fjOutRowCol=idx/d ∧ bankNumbers out fjOutRowCol<fjStates n ∧
      bankNumbers out fjOutLabelCol=(idx%d)/fjWidth n ∧ bankNumbers out fjOutLabelCol<fjLabels n m ∧
      bankNumbers out fjBitRemainderCol=(idx%d)%fjWidth n ∧ bankNumbers out fjBitRemainderCol<fjWidth n ∧
      (∀ k,k≠fjBitRemainderCol → k≠fjOutRowCol → k≠fjOutLabelCol → k≠fjDivScratchCol →
        bankNumbers out k=v k) ∧ u b=marker ∧ u (b+1+128*ws.length)=marker := by
  let v := bankNumbers ws
  let d := fjLabels n m*fjWidth n
  have hWpos : 0<fjWidth n := by unfold fjWidth tableBitWidth; omega
  have hMpos : 0<fjLabels n m := by unfold fjLabels; omega
  have hd : 0<d := Nat.mul_pos hMpos hWpos
  change v fjRowSpanCol=d at hSpan
  change v fjOutWidthCol=fjWidth n at hW
  change v fjBitRemainderCol=idx at hVal
  have hW' : 0<v fjOutWidthCol := by rw [hW]; exact hWpos
  have hd' : 0<v fjRowSpanCol := by rw [hSpan]; exact hd
  have hFit : v fjBitRemainderCol<2^ws.length := by
    exact column_value_fits fjBitRemainderCol ws
  obtain ⟨u,out,hRun,hData,hLen,hOut,hLeft,hRight⟩ :=
    physical_division_schedule fjDivScratchCol fjPayloadDivisions v (fjPayloadDecoded v)
      (fj_payload_plan_safe _ _ hd' hW' h1 hRow hLabel hFit) x i b t ws rfl (fun _ _ => rfl) hL hRows hR
  obtain ⟨hp,ha,hj⟩ := fj_payload_decoded_exact v hRow hLabel
  rw [hVal,hSpan] at hp ha hj
  rw [hW] at ha hj
  have hOutRow : bankNumbers out fjOutRowCol=idx/d := (hOut _ (by decide)).trans hp
  have hOutLabel : bankNumbers out fjOutLabelCol=(idx%d)/fjWidth n := (hOut _ (by decide)).trans ha
  have hOutBit : bankNumbers out fjBitRemainderCol=(idx%d)%fjWidth n := (hOut _ (by decide)).trans hj
  refine ⟨u,out,hRun,hData,hLen,hOutRow,?_,hOutLabel,?_,hOutBit,?_,?_,hLeft,hRight⟩
  · rw [hOutRow,Nat.div_lt_iff_lt_mul hd]
    exact hIdx
  · rw [hOutLabel,Nat.div_lt_iff_lt_mul hWpos]
    exact Nat.mod_lt idx hd
  · rw [hOutBit]; exact Nat.mod_lt _ hWpos
  · intro k hk hp ha hs
    exact (hOut k hs).trans (fj_payload_decoded_frame v k hk hp ha)

end P13.Diagnostics.Indexed.PhysicalAdapter
