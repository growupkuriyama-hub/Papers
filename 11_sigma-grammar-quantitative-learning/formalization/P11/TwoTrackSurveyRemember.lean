import P11.TwoTrackSurveyObserved

/-! Deterministic OR-update after a verified survey observation.
A false observation returns immediately without writes. A true
observation runs the physical all-ones write on the flag column.
Both branches return at the odd delimiter with all other columns live. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (column)

abbrev setFromOddSize := 2+Wide.size slots
def setFromOdd : Source setFromOddSize 2 :=
  link enterSurvey setFound.macro enteredSurvey (fun _ => (setFound.macro (c:=2)).initial)
def setFromOddExit : Fin setFromOddSize → Bool := finalExit (Wide.exit (C:=slots))
def setFromOddStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config setFromOddSize n := mapConfig leftPC (oddStart i b t)

theorem set_from_odd_replay {n N b W k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (hk : b+1+C*W≤k) (hW : 0<W) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤4*(slots*W)+5 ∧
      FirstExit setFromOdd inp setFromOddExit (setFromOddStart i b B.tape) w
        (mapConfig rightPC (censusArithResult true i b V.tape)) ∧
      BoundedTrace setFromOdd inp (2*k+1) (setFromOddStart i b B.tape) w ∧
      0<value (column flagSlot V.rows) ∧
      (∀ p, p≠flagSlot → column p V.rows=column p B.rows) := by
  obtain ⟨w,V,hl,ht,hs,hn,hc⟩ := census_set_found_replay inp i B hW
  obtain ⟨he,hb⟩ := odd_entry_trace (k:=2*k+1) inp i b B.tape (by omega)
  have hh : resumeConfig (fun (_ : Fin 2) => (setFound.macro (c:=2)).initial) (oddEnd i b B.tape)=
      censusArithStart setFound i b B.tape := rfl
  obtain ⟨hr,hs'⟩ := he.sequential enterSurvey setFound.macro enteredSurvey (Wide.exit (C:=slots))
    (fun _ => (setFound.macro (c:=2)).initial) inp 0 (hh.symm ▸ ht) hb (hh.symm ▸ hs.mono (by omega))
  exact ⟨[0]++0::w,V,by simp; omega,hr,hs',hn,hc⟩

abbrev flagControlSize := 1+setFromOddSize

def flagControl : Source flagControlSize 2 where
  initial := leftPC 0
  action p x t a :=
    match finSumFinEquiv.symm p with
    | .inl _ => .next p t .stay .stay
    | .inr q => mapOp rightPC (setFromOdd.action q x t a)

def flagControlExit (p : Fin flagControlSize) : Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => true
  | .inr q => setFromOddExit q

def flagControlPC (f : Bool) : Fin flagControlSize :=
  if f then rightPC setFromOdd.initial else leftPC 0

def rememberedPC (f : Bool) : Fin flagControlSize :=
  if f then rightPC (rightPC ((Wide.codec slots).symm (Wide.done true))) else leftPC 0

def flagControlStart {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config flagControlSize n := some (some (flagControlPC f,i,2*b+1,t))

def flagControlDone {n : ℕ} (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config flagControlSize n := some (some (rememberedPC f,i,2*b+1,t))

def Bank.found {N b W : ℕ} (B : Bank N b W) : Bool := decide (0<value (column flagSlot B.rows))

theorem flag_control_map_step {n : ℕ} (inp : Fin n → Bool) (x : Config setFromOddSize n) (a : Fin 2) :
    step flagControl inp (mapConfig (rightPC (q:=1)) x) a =
      mapConfig rightPC (step setFromOdd inp x a) := by
  rcases x with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,flagControl,mapConfig,rightPC,Equiv.symm_apply_apply]
  cases setFromOdd.action p (readInput inp i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next q d di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj,mapOp,rightPC]

theorem flag_control_exit_map {n : ℕ} (x : Config setFromOddSize n) :
    atExit flagControlExit (mapConfig (rightPC (q:=1)) x)=atExit setFromOddExit x := by
  rcases x with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp [atExit,flagControlExit,mapConfig,rightPC]

private theorem flag_control_lift {n k : ℕ} (inp : Fin n → Bool)
    {x y : Config setFromOddSize n} {w : List (Fin 2)}
    (h : FirstExit setFromOdd inp setFromOddExit x w y)
    (hs : BoundedTrace setFromOdd inp k x w) :
    FirstExit flagControl inp flagControlExit (mapConfig rightPC x) w (mapConfig rightPC y) ∧
    BoundedTrace flagControl inp k (mapConfig rightPC x) w := by
  induction h with
  | done ht =>
    cases hs with
    | nil hp => exact ⟨.done (by rwa [flag_control_exit_map]),.nil (by rwa [head_mapConfig])⟩
  | @more p a w o ht hf ih =>
    cases hs with
    | cons hp hp' =>
      obtain ⟨h₁,h₂⟩ := ih hp'
      exact ⟨.more (by rwa [flag_control_exit_map]) (by rwa [flag_control_map_step]),
        .cons (by rwa [head_mapConfig]) (by rwa [flag_control_map_step])⟩

theorem flag_control_replay {n N b W k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (f : Bool) (hk : b+1+C*W≤k) (hW : 0<W) :
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤4*(slots*W)+5 ∧
      FirstExit flagControl inp flagControlExit (flagControlStart f i b B.tape) w
        (flagControlDone f i b V.tape) ∧
      BoundedTrace flagControl inp (2*k+1) (flagControlStart f i b B.tape) w ∧
      V.found=(f || B.found) ∧
      (∀ p, p≠flagSlot → column p V.rows=column p B.rows) := by
  cases f
  · refine ⟨[],B,by simp,.done (by rfl),.nil ?_,rfl,fun _ _ => rfl⟩
    change 2*b+1≤2*k+1
    omega
  · obtain ⟨w,V,hl,ht,hs,hn,hc⟩ := set_from_odd_replay inp i B hk hW
    obtain ⟨h₁,h₂⟩ := flag_control_lift inp ht hs
    exact ⟨w,V,hl,h₁,h₂,by simp [Bank.found,hn],hc⟩

theorem flag_control_blind {n : ℕ} (inp : Fin n → Bool)
    (x : Config flagControlSize n) (a d : Fin 2) :
    step flagControl inp x a=step flagControl inp x d := by
  rcases x with _ | (_ | ⟨q,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,flagControl]
  cases h : finSumFinEquiv.symm q with
  | inl p => rfl
  | inr p =>
    simp only [setFromOdd,link]
    cases h' : finSumFinEquiv.symm p <;> rfl

theorem flag_control_first_return {n N b W k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2))
    (B : Bank N b W) (f : Bool) (hk : b+1+C*W≤k) (hW : 0<W)
    {w : List (Fin 2)} {p : Config flagControlSize n}
    (h : FirstExit flagControl inp flagControlExit (flagControlStart f i b B.tape) w p) :
    ∃ V : Bank N b W, p=flagControlDone f i b V.tape ∧
      V.found=(f || B.found) ∧ (∀ p, p≠flagSlot → column p V.rows=column p B.rows) := by
  obtain ⟨_,V,_,ht,_,hb,hc⟩ := flag_control_replay inp i B f hk hW
  exact ⟨V,h.same_result (flag_control_blind inp) ht,hb,hc⟩

def rememberCall (q : Query) (p : Fin (includeSize+(2+q.block.controls))) : Fin flagControlSize :=
  match finSumFinEquiv.symm p with
  | .inl _ => flagControlPC false
  | .inr r =>
    match finSumFinEquiv.symm r with
    | .inl _ => flagControlPC false
    | .inr v => flagControlPC (q.block.returned v==some 1)

theorem remember_call_flag (q : Query) (f : Bool) :
    rememberCall q (rightPC (rightPC (q.resultPC f)))=flagControlPC f := by
  simp only [rememberCall,rightPC,Equiv.symm_apply_apply,query_label]
  cases f <;> rfl

def Query.rememberInclude (q : Query) :
    Source ((includeSize+(2+q.block.controls))+flagControlSize) 2 :=
  link q.observedInclude flagControl q.observedExit (rememberCall q)

def Query.rememberExit (q : Query) :
    Fin ((includeSize+(2+q.block.controls))+flagControlSize) → Bool :=
  finalExit flagControlExit

def Query.rememberStart {n : ℕ} (q : Query) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config ((includeSize+(2+q.block.controls))+flagControlSize) n :=
  mapConfig leftPC (q.observeStart i b t)

def Query.rememberDone {n : ℕ} (q : Query) (f : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config ((includeSize+(2+q.block.controls))+flagControlSize) n :=
  mapConfig rightPC (flagControlDone f i b t)

private theorem remember_resume {N : ℕ} (q : Query) (A : Fin N → Fin N → Bool)
    (s z x y : Fin N) (j : Fin (Wide.graphSize s z+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (rememberCall q) (q.observeDone A s z x y j b t)=
      flagControlStart (q.observe A x y) (q.resultInput s z x y j) b t := by
  change some (some (rememberCall q (rightPC (rightPC (q.resultPC (q.observe A x y)))),
    q.resultInput s z x y j,2*b+1,t)) = _
  rw [remember_call_flag]
  rfl

/-- A successful inclusion represents a real bounded walk, counts it
once, and ORs its actually observed predicate into the live flag. -/
theorem remembered_include_sound {N b W k : ℕ} (q : Query) (A : Fin N → Fin N → Bool)
    (s z source x y : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (d : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val)
    (hdepth : value (column depthSlot B.rows)=d) (hfit : value (column countSlot B.rows)+1<2^W)
    {w : List (Fin 2)} {p : Config ((includeSize+(2+q.block.controls))+flagControlSize) (Wide.graphSize s z)}
    (h : FirstExit q.rememberInclude (Wide.graphInput (Wide.graphArc A) s z) q.rememberExit
      (q.rememberStart i b B.tape) w p)
    (hs : BoundedTrace q.rememberInclude (Wide.graphInput (Wide.graphArc A) s z) (2*k+1)
      (q.rememberStart i b B.tape) w) :
    Walk (Wide.graphDelta A) x d source ∧
      ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
        p=q.rememberDone (q.observe A x y) j b V.tape ∧
        value (column countSlot V.rows)=value (column countSlot B.rows)+1 ∧
        V.found=(q.observe A x y || B.found) ∧
        (∀ p, od p≠countSlot → od p≠flagSlot → column (od p) V.rows=column (od p) B.rows) := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨p,v,a,_,w',_,rfl,h₁,hs₁,h₂,_⟩ := h.sequential_inverse q.observedInclude flagControl
    q.observedExit flagControlExit (rememberCall q) inp _ _ _ hs
  obtain ⟨hw,j,D,rfl,hc,hpres⟩ :=
    observed_include_sound q A s z source x y i B d hk hcap hsrc hx hy hdepth hfit h₁ hs₁
  rw [remember_resume] at h₂
  obtain ⟨V,rfl,hf,hkeep⟩ := flag_control_first_return inp (q.resultInput s z x y j) D
    (q.observe A x y) hk hW h₂
  have hf' : D.found=B.found := by
    unfold Bank.found
    rw [show column flagSlot D.rows=column flagSlot B.rows from hpres 4 (by decide)]
  refine ⟨hw,_,V,rfl,?_,by rwa [hf'] at hf,fun p hp₁ hp₂ => (hkeep _ hp₂).trans (hpres _ hp₁)⟩
  rw [show column countSlot V.rows=column countSlot D.rows from hkeep countSlot (by decide)]
  exact hc

theorem remembered_include_complete {N b W k : ℕ} (q : Query) (A : Fin N → Fin N → Bool)
    (s z source x y : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (d : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W) (hW : 0<W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val)
    (hdepth : value (column depthSlot B.rows)=d) (hfit : value (column countSlot B.rows)+1<2^W)
    (hw : Walk (Wide.graphDelta A) x d source) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (p : Config ((includeSize+(2+q.block.controls))+flagControlSize) (Wide.graphSize s z)),
      w.length ≤ includeCost (Wide.graphSize s z) W d+q.cost (Wide.graphSize s z) W+4*(slots*W)+9 ∧
      FirstExit q.rememberInclude inp q.rememberExit (q.rememberStart i b B.tape) w p ∧
      BoundedTrace q.rememberInclude inp (2*k+1) (q.rememberStart i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,p,hl,h,hs⟩ := observed_include_complete q A s z source x y i B d hk hcap hsrc hx hy hdepth hfit hw
  obtain ⟨_,j,D,rfl,_,_⟩ := observed_include_sound q A s z source x y i B d hk hcap hsrc hx hy hdepth hfit h hs
  obtain ⟨v,V,hv,hf,hs',_,_⟩ := flag_control_replay inp (q.resultInput s z x y j) D (q.observe A x y) hk hW
  have hr := remember_resume q A s z x y j b D.tape
  obtain ⟨he,hb⟩ := h.sequential q.observedInclude flagControl q.observedExit flagControlExit
    (rememberCall q) inp 0 (hr.symm ▸ hf) hs (hr.symm ▸ hs')
  exact ⟨w++0::v,_,by simp; omega,he,hb⟩

/-- Once the previous layer's count is known, the edge predicate
detects exactly the next layer, including the source itself. The
normalized diagonal provides the reflexive case without an extra
physical branch. -/
theorem checked_edge_flag_iff {N : ℕ} (A : Fin N → Fin N → Bool)
    (source query : Fin N) (d : ℕ) (f : Bool) :
    Survey (Wide.graphDelta A) source d (fun x => Query.edge.observe A x query)
      (Machine.down (Machine.ordinalVertex source) N) (layer (Wide.graphDelta A) source d).card f ↔
      (f=true ↔ Walk (Wide.graphDelta A) query (d+1) source) := by
  let P := fun x => Query.edge.observe A x query
  have hArc : (∃ x ∈ layer (Wide.graphDelta A) source d, P x=true) ↔
      Walk (Wide.graphDelta A) query (d+1) source := by
    rw [walk_next]
    constructor
    · rintro ⟨x,hx,hp⟩
      exact .inr ⟨x,(mem_layer _ _ _ _).mp hx,(Wide.graphArc_iff A x query).mp hp⟩
    · rintro (rfl | ⟨x,hx,hp⟩)
      · exact ⟨source,(mem_layer _ _ _ _).mpr (.stop _),by simp [P,Query.observe,Wide.graphArc]⟩
      · exact ⟨x,(mem_layer _ _ _ _).mpr hx,(Wide.graphArc_iff A x query).mpr hp⟩
  constructor
  · intro h
    exact (h.flag_exact (Machine.ordinal_nodup source)).trans hArc
  · intro h
    obtain ⟨g,hg⟩ := Survey.at_exact_count (Wide.graphDelta A) source d P _
      (Machine.ordinal_nodup source) (Machine.ordinal_mem source)
    have hg' := (hg.flag_exact (Machine.ordinal_nodup source)).trans hArc
    have hf : f=g := by
      cases f <;> cases g <;> simp_all
    exact hf.symm ▸ hg

theorem checked_target_false_iff {N : ℕ} (A : Fin N → Fin N → Bool)
    (source target : Fin N) (d : ℕ) :
    Survey (Wide.graphDelta A) source d (fun x => Query.target.observe A x target)
      (Machine.down (Machine.ordinalVertex source) N) (layer (Wide.graphDelta A) source d).card false ↔
      ¬ Walk (Wide.graphDelta A) target d source := by
  have h (x : Fin N) : Query.target.observe A x target = decide (x=target) := by
    by_cases hh : x=target <;> simp [Query.observe,hh]
  simp only [h]
  exact survey_nonmember_iff (Wide.graphDelta A) source target d _
    (Machine.ordinal_nodup source) (Machine.ordinal_mem source)

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
