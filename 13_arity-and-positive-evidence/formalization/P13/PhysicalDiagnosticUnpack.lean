import P13.PhysicalDivisionSchedule
import P13.MixedRadixFields

/-! Actual extraction of all nine numerical pieces of the running
diagnostic-vertex ordinal. Its argument has already had the two
reserved codes removed; classification and subtraction are separate
from this eight-division callable routine. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream.Config
open P11.Complexity.WorkTape
open P13.Diagnostics.Indexed.TransitionTape
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

private def d₀ : Fin 5↪Fin 14 := ⟨![4,5,1,6,0],by decide⟩
private def d₁ : Fin 5↪Fin 14 := ⟨![2,6,1,7,0],by decide⟩
private def d₂ : Fin 5↪Fin 14 := ⟨![2,7,1,8,0],by decide⟩
private def d₃ : Fin 5↪Fin 14 := ⟨![3,8,1,9,0],by decide⟩
private def d₄ : Fin 5↪Fin 14 := ⟨![3,9,1,10,0],by decide⟩
private def d₅ : Fin 5↪Fin 14 := ⟨![2,10,1,11,0],by decide⟩
private def d₆ : Fin 5↪Fin 14 := ⟨![2,11,1,12,0],by decide⟩
private def d₇ : Fin 5↪Fin 14 := ⟨![2,12,1,13,0],by decide⟩

def diagnosticDivisions : List (Fin 5↪Fin 14) := [d₀,d₁,d₂,d₃,d₄,d₅,d₆,d₇]

def diagnosticInput (n m b raw : ℕ) (p : Fin 14) : ℕ :=
  match p.val with
  | 0 => 1
  | 2 => n
  | 3 => m
  | 4 => b+1
  | 5 => raw
  | _ => 0

def divPlanModel {C : ℕ} (width : ℕ) : List (Fin 5↪Fin C) → (Fin C→ℕ) → (Fin C→ℕ)×ℕ
  | [],vals => (vals,0)
  | e::es,vals =>
    let res := divPlanModel width es (divValues e vals)
    (res.1,divCost e width vals+1+res.2)

def diagnosticProgram : AlignedRoutine := serialCalls (diagnosticDivisions.map divCall)

def diagnosticModel (n m b raw width : ℕ) : (Fin 14→ℕ)×ℕ :=
  divPlanModel width diagnosticDivisions (diagnosticInput n m b raw)

private theorem div_chain (u v B : ℕ) (h : u<B) : u/v<B := (Nat.div_le_self ..).trans_lt h

theorem diagnostic_schedule_valid (n m b raw width : ℕ) (hn : 0<n) (hm : 0<m)
    (hFit : raw<2^width) :
    ValidDivisionSchedule 1 width diagnosticDivisions (diagnosticInput n m b raw)
      (diagnosticModel n m b raw width).1 (diagnosticModel n m b raw width).2 := by
  let p := diagnosticInput n m b raw
  change ValidDivisionSchedule 1 width [d₀,d₁,d₂,d₃,d₄,d₅,d₆,d₇] p _ _
  refine .cons rfl (Nat.succ_pos b) rfl ?_
    (.cons rfl hn rfl ?_ (.cons rfl hn rfl ?_ (.cons rfl hm rfl ?_ (.cons rfl hm rfl ?_
    (.cons rfl hn rfl ?_ (.cons rfl hn rfl ?_ (.cons rfl hn rfl ?_ .nil)))))))
  · change (0+raw/(b+1))<2^width
    simp only [Nat.zero_add]
    repeat' first | exact hFit | apply div_chain
  · change (0+(0+raw/(b+1))/n)<2^width
    simp only [Nat.zero_add]
    repeat' first | exact hFit | apply div_chain
  · change (0+(0+(0+raw/(b+1))/n)/n)<2^width
    simp only [Nat.zero_add]
    repeat' first | exact hFit | apply div_chain
  · change (0+(0+(0+(0+raw/(b+1))/n)/n)/m)<2^width
    simp only [Nat.zero_add]
    repeat' first | exact hFit | apply div_chain
  · change (0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)<2^width
    simp only [Nat.zero_add]
    repeat' first | exact hFit | apply div_chain
  · change (0+(0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)<2^width
    simp only [Nat.zero_add]
    repeat' first | exact hFit | apply div_chain
  · change (0+(0+(0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)/n)<2^width
    simp only [Nat.zero_add]
    repeat' first | exact hFit | apply div_chain
  · change (0+(0+(0+(0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)/n)/n)<2^width
    simp only [Nat.zero_add]
    repeat' first | exact hFit | apply div_chain

def diagnosticDigits (vals : Fin 14→ℕ) : List ℕ×ℕ :=
  ([vals 5,vals 6,vals 7,vals 8,vals 9,vals 10,vals 11,vals 12],vals 13)

theorem diagnostic_division_model (n m b raw width : ℕ) :
    diagnosticDigits (diagnosticModel n m b raw width).1=splitDigits (vertexRadices n m b) raw := by
  change ([raw%(b+1), (0+raw/(b+1))%n, (0+(0+raw/(b+1))/n)%n, (0+(0+(0+raw/(b+1))/n)/n)%m, (0+(0+(0+(0+raw/(b+1))/n)/n)/m)%m, (0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)%n, (0+(0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)%n, (0+(0+(0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)/n)%n],(0+(0+(0+(0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)/n)/n))=
    ([raw%(b+1), (raw/(b+1))%n, ((raw/(b+1))/n)%n, (((raw/(b+1))/n)/n)%m, ((((raw/(b+1))/n)/n)/m)%m, (((((raw/(b+1))/n)/n)/m)/m)%n, ((((((raw/(b+1))/n)/n)/m)/m)/n)%n, (((((((raw/(b+1))/n)/n)/m)/m)/n)/n)%n],((((((((raw/(b+1))/n)/n)/m)/m)/n)/n)/n))
  simp only [Nat.zero_add]

/-- A division that extracts one digit loops at most as many times
as the remaining integer. The other cost is a single bank scan. -/
def digitTapeDebit (scan : ℕ) : List ℕ→ℕ→ℕ
  | [],_ => 0
  | r::rs,z => (4*(z/r)+2)*scan+1+digitTapeDebit scan rs (z/r)

theorem digit_tape_debit_bound (scan : ℕ) (radices : List ℕ) (z : ℕ) :
    digitTapeDebit scan radices z≤radices.length*((4*z+2)*scan+1) := by
  induction radices generalizing z with
  | nil => simp [digitTapeDebit]
  | cons r rs ih =>
    have hq := Nat.div_le_self z r
    have hm : 4*(z/r)+2≤4*z+2 := by omega
    have hs := Nat.mul_le_mul_right scan hm
    have ht : (4*(z/r)+2)*scan+1≤(4*z+2)*scan+1 := Nat.add_le_add_right hs 1
    have hr := (ih (z/r)).trans (Nat.mul_le_mul_left rs.length ht)
    calc
      digitTapeDebit scan (r::rs) z ≤ (4*z+2)*scan+1+rs.length*((4*z+2)*scan+1) :=
        Nat.add_le_add ht hr
      _ = (r::rs).length*((4*z+2)*scan+1) := by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega


theorem diagnostic_model_debit (n m b raw width : ℕ) :
    (diagnosticModel n m b raw width).2≤8*((4*raw+2)*(4*(14*width)+3)+1) := by
  let scan := 4*(14*width)+3
  have h : (diagnosticModel n m b raw width).2=
      digitTapeDebit scan (vertexRadices n m b) raw := by
    change ((4*(raw/(b+1))+2)*scan+1+
    ((4*((0+raw/(b+1))/n)+2)*scan+1+
    ((4*((0+(0+raw/(b+1))/n)/n)+2)*scan+1+
    ((4*((0+(0+(0+raw/(b+1))/n)/n)/m)+2)*scan+1+
    ((4*((0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)+2)*scan+1+
    ((4*((0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)+2)*scan+1+
    ((4*((0+(0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)/n)+2)*scan+1+
    ((4*((0+(0+(0+(0+(0+(0+(0+raw/(b+1))/n)/n)/m)/m)/n)/n)/n)+2)*scan+1+
    0))))))))=digitTapeDebit scan (vertexRadices n m b) raw
    simp only [digitTapeDebit,vertexRadices,Nat.zero_add]
  rw [h]
  exact digit_tape_debit_bound scan (vertexRadices n m b) raw

theorem diagnostic_unpack_physical {l n m b : ℕ} (j : Fin (l+2)) (x : Fin l→Bool)
    (origin : ℕ) (t : ℕ→Symbol) (ws : List (Row 14))
    (phase : Fin 3) (p q z : Fin n) (a r : Fin m) (S T : Fin n) (fuel : Fin (b+1))
    (hData : followsBoard 1 (diagnosticInput n m b ((runningRank phase p q z a r S T fuel).val-2)) ws)
    (hL : t origin=marker) (hRows : Rows t (origin+1) ws)
    (hR : t (origin+1+14*ws.length)=marker) :
    let raw := (runningRank phase p q z a r S T fuel).val-2
    ∃ u out, AlignedRun diagnosticProgram x j (origin+1) (origin+1+14*ws.length)
        (diagnosticModel n m b raw ws.length).2 t u ∧
      Rows u (origin+1) out ∧ out.length=ws.length ∧
      diagnosticDigits (fun k => value (column k out))=
        ([fuel.val,T.val,S.val,r.val,a.val,z.val,q.val,p.val],phase.val) ∧
      u origin=marker ∧ u (origin+1+14*ws.length)=marker := by
  let raw := (runningRank phase p q z a r S T fuel).val-2
  have hFit : raw<2^ws.length := by
    have h5 := hData 5 (by decide)
    change value (column 5 ws)=raw at h5
    rw [←h5]
    exact column_value_fits 5 ws
  have hValid := diagnostic_schedule_valid n m b raw ws.length
    (Nat.zero_lt_of_lt p.isLt) (Nat.zero_lt_of_lt a.isLt) hFit
  obtain ⟨u,out,hRun,hOut,hLen,hValues,hLeft,hRight⟩ := physical_division_schedule 1 _ _ _ hValid x j
    origin t ws rfl hData hL hRows hR
  refine ⟨u,out,hRun,hOut,hLen,?_,hLeft,hRight⟩
  have h5 := hValues 5 (by decide)
  have h6 := hValues 6 (by decide)
  have h7 := hValues 7 (by decide)
  have h8 := hValues 8 (by decide)
  have h9 := hValues 9 (by decide)
  have h10 := hValues 10 (by decide)
  have h11 := hValues 11 (by decide)
  have h12 := hValues 12 (by decide)
  have h13 := hValues 13 (by decide)
  dsimp only [diagnosticDigits]
  rw [h5,h6,h7,h8,h9,h10,h11,h12,h13]
  change diagnosticDigits (diagnosticModel n m b raw ws.length).1=_
  rw [diagnostic_division_model]
  exact running_rank_split phase p q z a r S T fuel

end P13.Diagnostics.Indexed.PhysicalAdapter
