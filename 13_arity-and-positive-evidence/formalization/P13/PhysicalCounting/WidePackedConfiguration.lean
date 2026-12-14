import P13.PackedOrdinalArithmetic
import P13.PhysicalWideDivisionSchedule
import P13.PhysicalAlignedSubtract
import P13.PhysicalRegisterEqual

/-! Decode one live packed configuration in a writable portion of an
arbitrary wider bank. This is the three-division physical arithmetic
for its work word, head positions, and control. Active ordinal
decoding subtracts two to account for the reserved terminal codes. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph P11.Complexity.WorkTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (marker value)

private def workTapeDivision : Fin 5↪Fin 10 := ⟨![3,2,9,6,0],by decide⟩
private def workHeadDivision : Fin 5↪Fin 10 := ⟨![4,6,9,7,0],by decide⟩
private def inputHeadDivision : Fin 5↪Fin 10 := ⟨![5,7,9,8,0],by decide⟩
private def rankDivisions := [workTapeDivision,workHeadDivision,inputHeadDivision]

def packedRankBank (raw n k : ℕ) : Fin 10→ℕ := ![1,2,raw,2^(k+1),k+1,n+2,0,0,0,0]

private def rankDecoded (raw n k : ℕ) : Fin 10→ℕ :=
  divValues inputHeadDivision (divValues workHeadDivision (divValues workTapeDivision (packedRankBank raw n k)))

private theorem rank_schedule_fits {raw n k W : ℕ} (hr : raw<2^W) :
    ∃ cost, ValidDivisionSchedule 9 W rankDivisions (packedRankBank raw n k) (rankDecoded raw n k) cost := by
  let d := 2^(k+1)
  have h₁ : raw/d<2^W := (Nat.div_le_self _ _).trans_lt hr
  have h₂ : (raw/d)/(k+1)<2^W := (Nat.div_le_self _ _).trans_lt h₁
  have h₃ : ((raw/d)/(k+1))/(n+2)<2^W := (Nat.div_le_self _ _).trans_lt h₂
  refine ⟨_,.cons rfl ?_ ?_ ?_ (.cons rfl ?_ ?_ ?_ (.cons rfl ?_ ?_ ?_ .nil))⟩
  · exact Nat.two_pow_pos _
  · rfl
  · change 0+raw/(2^(k+1))<2^W
    simpa only [d,zero_add] using h₁
  · change 0<k+1
    omega
  · rfl
  · change 0+(0+raw/(2^(k+1)))/(k+1)<2^W
    simpa only [d,zero_add] using h₂
  · change 0<n+2
    omega
  · rfl
  · change 0+(0+(0+raw/(2^(k+1)))/(k+1))/(n+2)<2^W
    simpa only [d,zero_add] using h₃

private theorem rank_decoded_fields {q N k : ℕ} (p : Fin q) (I : Fin (N+2)) (J : Fin (k+1))
    (word : Fin (2^(k+1))) :
    let v := rankDecoded ((activeRank p I J word).val-2) N k
    v 2=word.val ∧ v 6=J.val ∧ v 7=I.val ∧ v 8=p.val := by
  obtain ⟨hWord,hWork,hIn,hCtrl⟩ := activeRank_divmod p I J word
  let raw := (activeRank p I J word).val-2
  change raw%(2^(k+1))=word.val ∧ (0+raw/(2^(k+1)))%(k+1)=J.val ∧
    (0+(0+raw/(2^(k+1)))/(k+1))%(N+2)=I.val ∧
    0+(0+(0+raw/(2^(k+1)))/(k+1))/(N+2)=p.val
  simpa only [zero_add] using And.intro hWord (And.intro hWork (And.intro hIn hCtrl))

def widePackedFields {C : ℕ} (L : Fin 10↪Fin C) : AlignedRoutine :=
  serialCalls ((rankDivisions.map (liftDivision L)).map divCall)

def widePackedActive {C : ℕ} (L : Fin 10↪Fin C) : AlignedRoutine :=
  (alignedSubtract (L 1) (L 2)).thenCall (widePackedFields L)

theorem wide_packed_active_first {C q N k : ℕ} (L : Fin 10↪Fin C)
    (x : Fin N→Bool) (i : Fin (N+2)) (b : ℕ) (t : ℕ→Symbol) (ws : List (Row C))
    (p : Fin q) (I : Fin (N+2)) (J : Fin (k+1)) (word : Fin (2^(k+1)))
    (hTwo : value (column (L 1) ws)=2)
    (hRank : value (column (L 2) ws)=(activeRank p I J word).val)
    (hInput : ∀ a,a≠9 → a≠2 → value (column (L a) ws)=packedRankBank 0 N k a)
    (hL : t b=marker) (hRows : Rows t (b+1) ws) (hR : t (b+1+C*ws.length)=marker) :
    ∃ u out debit, AlignedRun (widePackedActive L) x i (b+1) (b+1+C*ws.length) debit t u ∧
      Rows u (b+1) out ∧ out.length=ws.length ∧ u b=marker ∧ u (b+1+C*ws.length)=marker ∧
      value (column (L 2) out)=word.val ∧ value (column (L 6) out)=J.val ∧
      value (column (L 7) out)=I.val ∧ value (column (L 8) out)=p.val ∧
      ∀ a,a≠L 2 → a≠L 6 → a≠L 7 → a≠L 8 → a≠L 9 → column a out=column a ws := by
  let raw := (activeRank p I J word).val-2
  have hge : 2≤(activeRank p I J word).val := by rw [activeRank_value]; omega
  obtain ⟨v,w,hA,hDataA,hLenA,hRaw,hFrameA,hLA,hRA⟩ :=
    aligned_subtract_first (L 1) (L 2) x i b t ws (by rwa [hTwo,hRank]) hL hRows hR
  rw [hTwo,hRank] at hRaw
  have hFit : raw<2^w.length := by
    change value (column (L 2) w)=raw at hRaw
    rw [←hRaw]
    exact column_value_fits (L 2) w
  have hModel (a : Fin 10) (ha : a≠9) : value (column (L a) w)=packedRankBank raw N k a := by
    by_cases hr : a=2
    · subst a; exact hRaw
    · have hNot : L a≠L 2 := fun e => hr (L.injective e)
      rw [hFrameA _ hNot,hInput a ha hr]
      have hn : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
      rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rfl
      · rfl
      · exact (hr rfl).elim
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (ha rfl).elim
  obtain ⟨cost,hPlan⟩ := rank_schedule_fits (n:=N) (k:=k) hFit
  let vals := fun a : Fin C => value (column a w)
  obtain ⟨f,charge,hLift,hFields,hOlder,_⟩ :=
    division_schedule_lift L 9 hPlan vals hModel
  obtain ⟨u,out,hB,hData,hLen,hFinal,hLeft,hRight⟩ :=
    physical_division_schedule (L 9) _ _ _ hLift x i b v w rfl (fun _ _ => rfl) hLA hDataA (by rwa [hLenA])
  rw [hLenA] at hB hLen hRight
  have field (a : Fin 10) (ha : a≠9) : value (column (L a) out)=rankDecoded raw N k a :=
    (hFinal (L a) (fun e => ha (L.injective e))).trans (hFields a ha)
  obtain ⟨hWord,hJ,hI,hP⟩ := rank_decoded_fields p I J word
  refine ⟨u,out,_,hA.then hB,hData,hLen,hLeft,hRight,
    (field 2 (by decide)).trans hWord,(field 6 (by decide)).trans hJ,
    (field 7 (by decide)).trans hI,(field 8 (by decide)).trans hP,
    ?_⟩
  intro a h₂ h₆ h₇ h₈ h₉
  apply equal_bits_of_equal_value
  · simpa only [column,List.length_map] using hLen
  · by_cases hr : a∈Set.range L
    · obtain ⟨j,rfl⟩ := hr
      have h9 : j≠9 := fun h => h₉ (congrArg L h)
      have h2 : j≠2 := fun h => h₂ (congrArg L h)
      have h6 : j≠6 := fun h => h₆ (congrArg L h)
      have h7 : j≠7 := fun h => h₇ (congrArg L h)
      have h8 : j≠8 := fun h => h₈ (congrArg L h)
      rw [field j h9,hInput j h9 h2]
      have hj : j=0 ∨ j=1 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
      rcases hj with rfl|rfl|rfl|rfl|rfl <;> rfl
    · exact ((hFinal a h₉).trans (hOlder a hr)).trans (congrArg value (hFrameA a h₂))

end P13.Diagnostics.Indexed.PhysicalAdapter
