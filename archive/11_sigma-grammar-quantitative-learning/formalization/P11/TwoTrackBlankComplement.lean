import P11.TwoTrackBankPadding

/-! End-to-end physical binary complement on the literal encoded
graph, starting from a genuinely blank tape. The extra zero row
covers the boot's temporary workspace without creating a larger
unchecked workspace envelope for the decision suffix. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (column)

abbrev padOddSize := 2+bankPadSize
def padOdd : Source padOddSize 2 := link enterSurvey bankPad enteredSurvey (fun _ => bankPad.initial)
def padOddExit : Fin padOddSize → Bool := finalExit bankPadExit
def padOddStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config padOddSize n :=
  mapConfig leftPC (oddStart i b t)
def padOddDone {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config padOddSize n :=
  mapConfig rightPC (padDone i b t)

private theorem pad_odd_replay {n N b W : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (B : Bank N b W) :
    ∃ (w : List (Fin 2)) (V : Bank N b (W+1)),
      FirstExit padOdd inp padOddExit (padOddStart i b B.tape) w (padOddDone i b V.tape) ∧
      BoundedTrace padOdd inp (2*(b+1+C*(W+1))+1) (padOddStart i b B.tape) w ∧
      (∀ p, value (column p V.rows)=value (column p B.rows)) := by
  let k := 2*(b+1+C*(W+1))+1
  obtain ⟨w,V,hf,hs,hc⟩ := bank_pad_replay inp i B
  obtain ⟨h₀,hs₀⟩ := odd_entry_trace (k:=k) inp i b B.tape (by dsimp [k]; omega)
  have he : resumeConfig (fun (_ : Fin 2) => bankPad.initial) (oddEnd i b B.tape)=
      padStart i b B.tape := rfl
  obtain ⟨hr,hb⟩ := h₀.sequential enterSurvey bankPad enteredSurvey bankPadExit
    (fun _ => bankPad.initial) inp 0 (he.symm ▸ hf) hs₀ (he.symm ▸ hs)
  exact ⟨[0]++0::w,V,hr,hb,hc⟩

private theorem pad_odd_blind {n : ℕ} (inp : Fin n → Bool) (x : Config padOddSize n) (a d : Fin 2) :
    step padOdd inp x a=step padOdd inp x d := by
  rcases x with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,padOdd,link]
  cases h : finSumFinEquiv.symm p <;> rfl

abbrev blankPreparedSize := blankSeedSize+padOddSize
def blankPrepared : Source blankPreparedSize 2 :=
  link blankSeed padOdd blankSeedExit (fun _ => padOdd.initial)
def blankPreparedExit : Fin blankPreparedSize → Bool := finalExit padOddExit
def blankPreparedDone {n : ℕ} (i : Fin (n+2)) (t : ℕ → Symbol) : Config blankPreparedSize n :=
  mapConfig rightPC (padOddDone i 7 t)

def complementBound (W : ℕ) : ℕ := 2*(7+1+C*(W+1))+1

private theorem blank_seed_handoff {n : ℕ} (i : Fin (n+2)) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin blankSeedSize) => padOdd.initial) (blankSeedDone i t)=
      padOddStart i 7 t := rfl

theorem blank_prepare_replay {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N) :
    let n := Wide.graphSize s z
    let W := Length.width n
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (B : Bank N 7 (W+1)),
      FirstExit blankPrepared inp blankPreparedExit (initial blankPrepared) w
        (blankPreparedDone (Wide.graphDataStart s z) B.tape) ∧
      BoundedTrace blankPrepared inp (complementBound W) (initial blankPrepared) w ∧
      value (column sourceSlot B.rows)=s.val ∧ value (column depthSlot B.rows)=0 ∧
      value (column priorSlot B.rows)=1 := by
  let n := Wide.graphSize s z
  let W := Length.width n
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let i := Wide.graphDataStart s z
  obtain ⟨w,B,h₁,ht,hsrc,hdepth,hprior⟩ := blank_seed_replay A s z
  obtain ⟨v,V,h₂,hs,hc⟩ := pad_odd_replay inp i B
  have he := blank_seed_handoff i B.tape
  have hk : blankBound W≤complementBound W := by
    rw [blank_bound_exact]
    change 16*W+31≤2*(8+8*(W+1))+1
    omega
  have hb := ht.mono hk
  obtain ⟨hr,htrace⟩ := h₁.sequential blankSeed padOdd blankSeedExit padOddExit
    (fun _ => padOdd.initial) inp 0 (he.symm ▸ h₂) hb (he.symm ▸ hs)
  exact ⟨w++0::v,V,hr,htrace,(hc _).trans hsrc,(hc _).trans hdepth,(hc _).trans hprior⟩

theorem blank_prepare_first_return {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N)
    {w : List (Fin 2)} {p : Config blankPreparedSize (Wide.graphSize s z)}
    (h : FirstExit blankPrepared (Wide.graphInput (Wide.graphArc A) s z) blankPreparedExit
      (initial blankPrepared) w p) :
    ∃ B : Bank N 7 (Length.width (Wide.graphSize s z)+1),
      p=blankPreparedDone (Wide.graphDataStart s z) B.tape ∧
      value (column sourceSlot B.rows)=s.val ∧ value (column depthSlot B.rows)=0 ∧
      value (column priorSlot B.rows)=1 := by
  obtain ⟨_,B,h',_,hs,hd,hp⟩ := blank_prepare_replay A s z
  have he : p=blankPreparedDone (Wide.graphDataStart s z) B.tape := by
    apply h.same_result _ h'
    intro p a d
    rcases p with _ | (_ | ⟨p,i,j,t⟩)
    · rfl
    · rfl
    simp only [step,blankPrepared,link]
    cases hq : finSumFinEquiv.symm p with
    | inr q =>
      simp only [padOdd,link]
      cases h' : finSumFinEquiv.symm q <;> rfl
    | inl q =>
      simp only [blankSeed,link]
      cases h' : finSumFinEquiv.symm q <;> rfl
  exact ⟨B,he,hs,hd,hp⟩

abbrev blankComplementBodySize := blankPreparedSize+preparedComplementSize
def blankComplementBody : Source blankComplementBodySize 2 :=
  link blankPrepared preparedComplement blankPreparedExit (fun _ => preparedComplement.initial)
def blankComplementBodyExit : Fin blankComplementBodySize → Bool := finalExit preparedComplementExit

private theorem complement_start_after_boot {n : ℕ} (i : Fin (n+2)) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin blankPreparedSize) => preparedComplement.initial) (blankPreparedDone i t)=
      preparedComplementStart i 7 t := rfl

private theorem extra_width_fits (n : ℕ) : n<2^(Length.width n+1) := by
  have hn := Length.fits_width n
  rw [pow_succ]
  have hp : 0<2^Length.width n := Nat.pow_pos (by decide)
  omega

theorem blank_body_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    (∃ (w : List (Fin 2)) (p : Config blankComplementBodySize (Wide.graphSize s z)),
      FirstExit blankComplementBody inp blankComplementBodyExit (initial blankComplementBody) w p ∧
      BoundedTrace blankComplementBody inp (complementBound (Length.width (Wide.graphSize s z)))
        (initial blankComplementBody) w) ↔
    ¬ Relation.ReflTransGen (fun p q => A p q=true) s z := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let i := Wide.graphDataStart s z
  have hcap := extra_width_fits (Wide.graphSize s z)
  have hW : 0<Length.width (Wide.graphSize s z)+1 := by omega
  constructor
  · rintro ⟨w,p,h,ht⟩
    obtain ⟨x,y,a,_,v,_,rfl,h₁,_,h₂,hs₂⟩ :=
      h.sequential_inverse blankPrepared preparedComplement blankPreparedExit preparedComplementExit
        (fun _ => preparedComplement.initial) inp (initial blankPrepared) p w ht
    obtain ⟨B,rfl,hs,hd,hp⟩ := blank_prepare_first_return A s z h₁
    rw [complement_start_after_boot] at h₂ hs₂
    exact (prepared_complement_iff A s z i B hcap hW hs hd hp).mp ⟨v,y,h₂,hs₂⟩
  · intro h
    obtain ⟨w,B,h₁,hb,hs,hd,hp⟩ := blank_prepare_replay A s z
    obtain ⟨v,y,h₂,ht⟩ := (prepared_complement_iff A s z i B hcap hW hs hd hp).mpr h
    have he := complement_start_after_boot i B.tape
    obtain ⟨hr,htrace⟩ := h₁.sequential blankPrepared preparedComplement blankPreparedExit preparedComplementExit
      (fun _ => preparedComplement.initial) inp 0 (he.symm ▸ h₂) hb (he.symm ▸ ht)
    exact ⟨w++0::v,_,hr,htrace⟩

def blankComplement : Source (blankComplementBodySize+1) 2 :=
  acceptAtReturn blankComplementBody blankComplementBodyExit

/-- The fixed binary machine accepts from blank work tape iff the
actual explicitly encoded graph has no path from source to target. -/
theorem blank_complement_iff {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N) :
    Accepts (compile blankComplement) (Wide.graphInput (Wide.graphArc A) s z)
      (2*complementBound (Length.width (Wide.graphSize s z))+1) ↔
    ¬ Relation.ReflTransGen (fun p q => A p q=true) s z := by
  rw [accepts_iff_unbounded_within,←encode_initial]
  have hn : (initial blankComplementBody : Config blankComplementBodySize (Wide.graphSize s z))≠none := by
    simp [initial]
  exact (compiled_accept_at_return blankComplementBody blankComplementBodyExit
    (Wide.graphInput (Wide.graphArc A) s z) (initial blankComplementBody) hn).trans (blank_body_iff A s z)

theorem blank_complement_space_exact (W : ℕ) : 2*complementBound W+1=32*W+67 := by
  change 2*(2*(8+8*(W+1))+1)+1=32*W+67
  omega

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
