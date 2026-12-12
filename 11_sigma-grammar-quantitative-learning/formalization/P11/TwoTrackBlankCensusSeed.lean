import P11.TwoTrackPreparedComplement

/-! Blank-tape census initialization. The sixteen-column header
provides the odd left marker and reads the real source/dimension.
Install the even marker and seed the initial layer count to one. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (marker value)
open Wide (Row Rows column)

def installEven : Source 5 1 where
  initial := 0
  action p _ t _ :=
    if p=0 then .next 1 t .stay .left
    else if p=1 then .next 2 t .stay .left
    else if p=2 then .next 3 marker .stay .right
    else if p=3 then .next 4 t .stay .right
    else .next 4 t .stay .stay

def installExit (p : Fin 5) : Bool := p==4

def markAt {n : ℕ} (q : Fin 5) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config 5 n :=
  some (some (q,i,j,t))

private theorem mark_prompt {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (t : ℕ → Symbol)
    (hk : 16≤k) :
    FirstExit installEven inp installExit (markAt 0 i 16 t) [0,0,0,0]
      (markAt 4 i 16 (put t 14 marker)) ∧
    BoundedTrace installEven inp k (markAt 0 i 16 t) [0,0,0,0] := by
  have h₀ : step installEven inp (markAt 0 i 16 t) 0=markAt 1 i 15 t := by
    simp [step,installEven,markAt,move,moveNat,Counter.put_same]
  have h₁ : step installEven inp (markAt 1 i 15 t) 0=markAt 2 i 14 t := by
    simp [step,installEven,markAt,move,moveNat,Counter.put_same]
  have h₂ : step installEven inp (markAt 2 i 14 t) 0=markAt 3 i 15 (put t 14 marker) := by
    simp [step,installEven,markAt,move,moveNat]
  have h₃ : step installEven inp (markAt 3 i 15 (put t 14 marker)) 0=
      markAt 4 i 16 (put t 14 marker) := by
    simp only [step,installEven,markAt,show (3 : Fin 5)≠0 by decide,
      show (3 : Fin 5)≠1 by decide,show (3 : Fin 5)≠2 by decide,if_false,if_pos rfl,
      move,moveNat,Counter.put_same]
    simp [Counter.put_same]
  refine ⟨.more rfl ?_,.cons hk ?_⟩
  · rw [h₀]
    apply FirstExit.more (by rfl)
    rw [h₁]
    apply FirstExit.more (by rfl)
    rw [h₂]
    apply FirstExit.more (by rfl)
    rw [h₃]
    exact .done rfl
  · rw [h₀]
    apply BoundedTrace.cons (show 15≤k by omega)
    rw [h₁]
    apply BoundedTrace.cons (show 14≤k by omega)
    rw [h₂]
    apply BoundedTrace.cons (show 15≤k by omega)
    rw [h₃]
    exact .nil hk

private theorem rows_put_left {t : ℕ → Symbol} {j : ℕ} {xs : List (Row slots)}
    (h : Rows t j xs) (p : ℕ) (hpos : p<j) (v : Symbol) :
    Rows (put t p v) j xs := by
  induction h with
  | nil => exact .nil _
  | @cons k r rs hr ht ih =>
    refine .cons (fun q => ?_) (ih (by omega))
    rw [put,if_neg (show k+q.val≠p by omega)]
    exact hr q

def censusCols : List (Fin slots) := [ev dim,sourceSlot,querySlot]
abbrev censusHeaderSize := RowStride.sizeN 4 7+(2+(slots+2)+Wide.headerSize censusCols)
def censusHeader : Source censusHeaderSize 1 := Wide.bootHeader 4 (ev zero) censusCols
abbrev censusMarkedSize := censusHeaderSize+5
def censusMarked : Source censusMarkedSize 1 :=
  link censusHeader installEven (Wide.bootHeaderExit 4 censusCols) (fun _ => installEven.initial)
def censusMarkedExit : Fin censusMarkedSize → Bool := finalExit installExit

def blankBound (W : ℕ) : ℕ := RowStride.maxIndex (W+1) 4

theorem blank_bound_exact (W : ℕ) : blankBound W=16*W+31 := by
  have hh := RowStride.maxIndex_cells (W+1) 4
  change blankBound W+1=16*(W+1+1) at hh
  omega

private theorem census_marked_replay {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N) :
    let n := Wide.graphSize s z
    let W := Length.width n
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 1)) (B : Bank N 7 W),
      FirstExit censusMarked inp censusMarkedExit (initial censusMarked) w
        (mapConfig rightPC (markAt 4 (Wide.graphDataStart s z) 16 B.tape)) ∧
      BoundedTrace censusMarked inp (blankBound W) (initial censusMarked) w ∧
      value (column sourceSlot B.rows)=s.val ∧ value (column depthSlot B.rows)=0 ∧
      value (column priorSlot B.rows)=0 := by
  let n := Wide.graphSize s z
  let W := Length.width n
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let fields := Wide.graphFields (ev dim) sourceSlot querySlot s z
  have hz₀ : ∀ f ∈ fields, ev zero≠f.1 := by
    simp [fields,Wide.graphFields,sourceSlot,querySlot,show ev zero≠ev dim by decide,
      show ev zero≠od 0 by decide,show ev zero≠od 5 by decide]
  have hn : ∀ f ∈ fields, (f.1 : Fin slots).val≠0 := by
    simp [fields,Wide.graphFields,sourceSlot,querySlot,show (ev dim).val≠0 by decide,
      show (od 0).val≠0 by decide,show (od 5).val≠0 by decide]; decide
  obtain ⟨w,t,xs,_,h,ht,hw,hlen,hl,hr,hv⟩ := Wide.boot_header_first_exit 4 (ev zero) (by decide) inp
    (Wide.graph_fields (Wide.graphArc A) s z (ev dim) sourceSlot querySlot) hz₀ hn
  have hwid : xs.length=W := hlen
  have colVal (p : Fin slots) : value (column p xs)=
      (if p.val=0 then n else 0)+Wide.headerSum p [(4,N),(1,s.val),(11,z.val)] := hv p
  let V : Bank N 7 W := by
    refine ⟨put t 14 marker,xs,hwid,?_,?_,rows_put_left hw 14 (by decide) _,?_,?_,?_⟩
    · simp [put]
    · simpa [put] using hl
    · rw [show 2*(7+1+C*xs.length)=16+16*W by change 2*(8+8*xs.length)=_; rw [hwid]; omega]
      rw [put,if_neg (by omega)]
      exact hr
    · change value (column (2 : Fin slots) xs)=0
      rw [colVal]
      simp [Wide.headerSum]
    · change value (column (4 : Fin slots) xs)=N
      rw [colVal]
      simp [Wide.headerSum]
  obtain ⟨hm,hmt⟩ := mark_prompt (k:=blankBound W) inp (Wide.graphDataStart s z) t (by rw [blank_bound_exact]; omega)
  have he : resumeConfig (fun (_ : Fin censusHeaderSize) => installEven.initial)
      (mapConfig rightPC (mapConfig rightPC (Wide.headerResult censusCols (Wide.graphDataStart s z) 16 t))) =
        markAt 0 (Wide.graphDataStart s z) 16 t := rfl
  obtain ⟨hout,hbound⟩ := h.sequential censusHeader installEven (Wide.bootHeaderExit 4 censusCols)
    installExit (fun _ => installEven.initial) inp 0 (he.symm ▸ hm) ht (he.symm ▸ hmt)
  refine ⟨w++0::[0,0,0,0],V,hout,hbound,?_,?_,?_⟩
  · change value (column (1 : Fin slots) xs)=s.val
    rw [colVal]
    simp [Wide.headerSum]
  · change value (column (3 : Fin slots) xs)=0
    rw [colVal]
    simp [Wide.headerSum]
  · change value (column (15 : Fin slots) xs)=0
    rw [colVal]
    simp [Wide.headerSum]

def seedPrior : Wide.Command slots := ⟨.add,ev zero,priorSlot,true⟩
abbrev blankSeedSize := censusMarkedSize+Wide.size slots
def blankSeed : Source blankSeedSize 2 :=
  link (singleChoice censusMarked 2) seedPrior.macro censusMarkedExit
    (fun _ => (seedPrior.macro (c:=2)).initial)
def blankSeedExit : Fin blankSeedSize → Bool := finalExit (Wide.exit (C:=slots))

def blankSeedDone {n : ℕ} (i : Fin (n+2)) (t : ℕ → Symbol) : Config blankSeedSize n :=
  mapConfig rightPC (censusArithResult false i 7 t)

theorem blank_seed_replay {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N) :
    let n := Wide.graphSize s z
    let W := Length.width n
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (B : Bank N 7 W),
      FirstExit blankSeed inp blankSeedExit (initial blankSeed) w
        (blankSeedDone (Wide.graphDataStart s z) B.tape) ∧
      BoundedTrace blankSeed inp (blankBound W) (initial blankSeed) w ∧
      value (column sourceSlot B.rows)=s.val ∧ value (column depthSlot B.rows)=0 ∧
      value (column priorSlot B.rows)=1 := by
  let n := Wide.graphSize s z
  let W := Length.width n
  let inp := Wide.graphInput (Wide.graphArc A) s z
  let i := Wide.graphDataStart s z
  obtain ⟨w,B,h₁,hs₁,hsrc,hdepth,hprior⟩ := census_marked_replay A s z
  obtain ⟨hfirst,hspace⟩ := h₁.singleChoice hs₁ (0 : Fin 2)
  obtain ⟨v,V,_,h₂,hs₂,hr,hcols⟩ := census_arithmetic_replay inp i B seedPrior (by decide) (by decide)
  have hp : (seedPrior.effect B.rows).1=false ∧ value (column priorSlot (seedPrior.effect B.rows).2)=1 := by
    have hN : N≤n := by unfold n Wide.graphSize Wide.graphPrefix; omega
    have hs := s.isLt
    have hW : 0<W := by
      have hf := Length.fits_width n
      change n<2^W at hf
      by_contra he
      have hw : W=0 := by omega
      rw [hw] at hf
      simp at hf
      omega
    have hh := Wide.add_value (ev zero) priorSlot true B.rows
    have hcap : 1<2^B.rows.length := by
      rw [B.width]
      change 1<2^W
      exact Nat.one_lt_pow (by omega) (by decide)
    rw [B.zeroed,hprior] at hh
    change value (column priorSlot (seedPrior.effect B.rows).2)+
      2^B.rows.length*Register.bit (seedPrior.effect B.rows).1=0+0+Register.bit true at hh
    cases hf : (seedPrior.effect B.rows).1 <;> simp [hf,Register.bit] at hh ⊢ <;> omega
  rw [hp.1] at h₂
  have he : resumeConfig (fun (_ : Fin censusMarkedSize) => (seedPrior.macro (c:=2)).initial)
      (mapConfig rightPC (markAt 4 i 16 B.tape))=censusArithStart seedPrior i 7 B.tape := rfl
  have hs₂' := hs₂.mono (show 2*(7+1+C*W)≤blankBound W by
    rw [blank_bound_exact]; change 2*(8+8*W)≤16*W+31; omega)
  obtain ⟨hout,hbound⟩ := hfirst.sequential (singleChoice censusMarked 2) seedPrior.macro
    censusMarkedExit (Wide.exit (C:=slots)) (fun _ => (seedPrior.macro (c:=2)).initial)
    inp 0 (he.symm ▸ h₂) hspace (he.symm ▸ hs₂')
  exact ⟨_,V,hout,hbound,(congrArg value (hcols sourceSlot (by decide))).trans hsrc,
    (congrArg value (hcols depthSlot (by decide))).trans hdepth,by rw [hr]; exact hp.2⟩

theorem blank_seed_first_return {N : ℕ} (A : Fin N → Fin N → Bool) (s z : Fin N)
    {w : List (Fin 2)} {p : Config blankSeedSize (Wide.graphSize s z)}
    (h : FirstExit blankSeed (Wide.graphInput (Wide.graphArc A) s z) blankSeedExit (initial blankSeed) w p) :
    ∃ B : Bank N 7 (Length.width (Wide.graphSize s z)),
      p=blankSeedDone (Wide.graphDataStart s z) B.tape ∧ value (column sourceSlot B.rows)=s.val ∧
      value (column depthSlot B.rows)=0 ∧ value (column priorSlot B.rows)=1 := by
  obtain ⟨_,B,h',_,hs,hd,hp⟩ := blank_seed_replay A s z
  have he : p=blankSeedDone (Wide.graphDataStart s z) B.tape := by
    apply h.same_result _ h'
    intro p a d
    rcases p with _ | (_ | ⟨p,i,j,t⟩)
    · rfl
    · rfl
    simp only [step,blankSeed,link]
    cases hq : finSumFinEquiv.symm p <;> rfl
  exact ⟨B,he,hs,hd,hp⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
