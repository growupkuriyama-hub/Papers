import P11.TwoTrackSurveyPredicate

/-! The actual one-vertex inclusion, now with its observed predicate.
The walk and count update precede the predicate test. The shared
bank and control result can be consumed by a persistent OR update. -/
namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape

open Outgoing CommandLoop
open P11.FixedTyping.LabelledGraph
open P11.FixedTyping.LabelledGraph.Stream
open Counter (value)
open Wide (column)

def enterSurvey : Source 2 2 where
  initial := 0
  action q _ t _ := if q=0 then .next 1 t .stay .right else .next 1 t .stay .stay

def enteredSurvey (p : Fin 2) : Bool := p==1

def oddStart {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config 2 n :=
  some (some (0,i,2*b+1,t))

def oddEnd {n : ℕ} (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) : Config 2 n :=
  some (some (1,i,2*(b+1),t))

theorem step_odd_start {n : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (a : Fin 2) :
    step enterSurvey inp (oddStart i b t) a=oddEnd i b t := by
  rw [oddEnd,show 2*(b+1)=2*b+1+1 by omega]
  simp [step,enterSurvey,oddStart,oddEnd,move,moveNat,Counter.put_same]

theorem odd_entry_trace {n k : ℕ} (inp : Fin n → Bool) (i : Fin (n+2)) (b : ℕ)
    (t : ℕ → Symbol) (hk : 2*(b+1)≤k) :
    FirstExit enterSurvey inp enteredSurvey (oddStart i b t) [0] (oddEnd i b t) ∧
    BoundedTrace enterSurvey inp k (oddStart i b t) [0] := by
  have he := step_odd_start inp i b t 0
  constructor
  · exact .more rfl (he ▸ .done rfl)
  · exact .cons (show head (oddStart i b t)≤k from by change 2*b+1≤k; omega)
      (he ▸ .nil hk)

def Query.afterOdd (q : Query) : Source (2+q.block.controls) 2 :=
  link enterSurvey q.block.source enteredSurvey (fun _ => q.block.source.initial)

def Query.afterOddExit (q : Query) : Fin (2+q.block.controls) → Bool := finalExit q.block.exit

def Query.afterOddStart {n : ℕ} (q : Query) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (2+q.block.controls) n := mapConfig leftPC (oddStart i b t)

private theorem odd_query_replay {N b W k : ℕ} (q : Query) (A : Fin N → Fin N → Bool) (s z x y : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (V : Bank N b W),
      w.length≤q.cost (Wide.graphSize s z) W+2 ∧
      FirstExit q.afterOdd inp q.afterOddExit (q.afterOddStart i b B.tape) w
        (mapConfig rightPC (q.result A s z x y i b V.tape)) ∧
      BoundedTrace q.afterOdd inp (2*k+1) (q.afterOddStart i b B.tape) w ∧
      (∀ p, column (od p) V.rows=column (od p) B.rows) := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,V,hl,ht,hs,hc⟩ := query_replay q A s z x y i B hcap hx hy
  obtain ⟨he,hb⟩ := odd_entry_trace (k:=2*k+1) inp i b B.tape (by omega)
  have hh : resumeConfig (fun (_ : Fin 2) => q.block.source.initial) (oddEnd i b B.tape)=
      q.start i b B.tape := rfl
  obtain ⟨hr,hs'⟩ := he.sequential enterSurvey q.block.source enteredSurvey q.block.exit
    (fun _ => q.block.source.initial) inp 0 (hh.symm ▸ ht) hb (hh.symm ▸ hs.mono (by omega))
  exact ⟨[0]++0::w,V,by simp; omega,hr,hs',hc⟩

private theorem odd_query_sound {N b W k : ℕ} (q : Query) (A : Fin N → Fin N → Bool) (s z x y : Fin N)
    (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val)
    {w : List (Fin 2)} {o : Config (2+q.block.controls) (Wide.graphSize s z)}
    (h : FirstExit q.afterOdd (Wide.graphInput (Wide.graphArc A) s z) q.afterOddExit
      (q.afterOddStart i b B.tape) w o)
    (hs : BoundedTrace q.afterOdd (Wide.graphInput (Wide.graphArc A) s z) (2*k+1)
      (q.afterOddStart i b B.tape) w) :
    ∃ V : Bank N b W, o=mapConfig rightPC (q.result A s z x y i b V.tape) ∧
      (∀ p, column (od p) V.rows=column (od p) B.rows) := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨he,_⟩ := odd_entry_trace (k:=2*k+1) inp i b B.tape (by omega)
  obtain ⟨p,v,a,_,w',_,rfl,h₁,_,h₂,_⟩ := h.sequential_inverse enterSurvey q.block.source
    enteredSurvey q.block.exit (fun _ => q.block.source.initial) inp _ _ _ hs
  have hs' := h₁.same_result (by intro p a d; cases p with
    | none => rfl
    | some p => cases p with
      | none => rfl
      | some p => rfl) he
  have hh : resumeConfig (fun (_ : Fin 2) => q.block.source.initial) (oddEnd i b B.tape)=
      q.start i b B.tape := rfl
  rw [hs',hh] at h₂
  obtain ⟨V,rfl,hc⟩ := query_first_return q A s z x y i B hcap hx hy h₂
  exact ⟨V,rfl,hc⟩

def Query.observedInclude (q : Query) : Source (includeSize+(2+q.block.controls)) 2 :=
  link includeVertex q.afterOdd includeExit (fun _ => q.afterOdd.initial)

def Query.observedExit (q : Query) : Fin (includeSize+(2+q.block.controls)) → Bool :=
  finalExit q.afterOddExit

def Query.observeStart {n : ℕ} (q : Query) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (includeSize+(2+q.block.controls)) n := mapConfig leftPC (includeStart i b t)

def Query.observeDone {N : ℕ} (q : Query) (A : Fin N → Fin N → Bool) (s z x y : Fin N)
    (j : Fin (Wide.graphSize s z+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (includeSize+(2+q.block.controls)) (Wide.graphSize s z) :=
  mapConfig rightPC (mapConfig rightPC (q.result A s z x y j b t))

private theorem call_after_inclusion {n : ℕ} (q : Query) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    resumeConfig (fun (_ : Fin includeSize) => q.afterOdd.initial) (includeDone i b t)=
      q.afterOddStart i b t := rfl

theorem observed_include_sound {N b W k : ℕ} (q : Query) (A : Fin N → Fin N → Bool)
    (s z source x y : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (d : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val)
    (hdepth : value (column depthSlot B.rows)=d) (hfit : value (column countSlot B.rows)+1<2^W)
    {w : List (Fin 2)} {p : Config (includeSize+(2+q.block.controls)) (Wide.graphSize s z)}
    (h : FirstExit q.observedInclude (Wide.graphInput (Wide.graphArc A) s z) q.observedExit
      (q.observeStart i b B.tape) w p)
    (hs : BoundedTrace q.observedInclude (Wide.graphInput (Wide.graphArc A) s z) (2*k+1)
      (q.observeStart i b B.tape) w) :
    Walk (Wide.graphDelta A) x d source ∧
      ∃ (j : Fin (Wide.graphSize s z+2)) (V : Bank N b W),
        p=q.observeDone A s z x y j b V.tape ∧
        value (column countSlot V.rows)=value (column countSlot B.rows)+1 ∧
        (∀ p, od p≠countSlot → column (od p) V.rows=column (od p) B.rows) := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨p,v,a,_,w',_,rfl,h₁,hs₁,h₂,hs₂⟩ := h.sequential_inverse includeVertex q.afterOdd includeExit
    q.afterOddExit (fun _ => q.afterOdd.initial) inp _ _ _ hs
  obtain ⟨hw,j,D,hp,hc,hpres⟩ :=
    include_return_sound A s z source x i B d hk hcap hsrc hx hdepth hfit h₁ hs₁
  rw [hp,call_after_inclusion] at h₂ hs₂
  have hindex : value (column indexSlot D.rows)=x.val :=
    (congrArg value (hpres 2 (by decide))).trans hx
  have hquery : value (column querySlot D.rows)=y.val :=
    (congrArg value (hpres 5 (by decide))).trans hy
  obtain ⟨V,rfl,hkeep⟩ := odd_query_sound q A s z x y j D hk hcap hindex hquery h₂ hs₂
  exact ⟨hw,j,V,rfl,(congrArg value (hkeep 3)).trans hc,fun r hr => (hkeep r).trans (hpres r hr)⟩

theorem observed_include_complete {N b W k : ℕ} (q : Query) (A : Fin N → Fin N → Bool)
    (s z source x y : Fin N) (i : Fin (Wide.graphSize s z+2)) (B : Bank N b W) (d : ℕ)
    (hk : b+1+C*W≤k) (hcap : Wide.graphSize s z<2^W)
    (hsrc : value (column sourceSlot B.rows)=source.val)
    (hx : value (column indexSlot B.rows)=x.val) (hy : value (column querySlot B.rows)=y.val)
    (hdepth : value (column depthSlot B.rows)=d) (hfit : value (column countSlot B.rows)+1<2^W)
    (hw : Walk (Wide.graphDelta A) x d source) :
    let inp := Wide.graphInput (Wide.graphArc A) s z
    ∃ (w : List (Fin 2)) (p : Config (includeSize+(2+q.block.controls)) (Wide.graphSize s z)),
      w.length ≤ includeCost (Wide.graphSize s z) W d +q.cost (Wide.graphSize s z) W+3 ∧
      FirstExit q.observedInclude inp q.observedExit (q.observeStart i b B.tape) w p ∧
      BoundedTrace q.observedInclude inp (2*k+1) (q.observeStart i b B.tape) w := by
  let inp := Wide.graphInput (Wide.graphArc A) s z
  obtain ⟨w,p,hl,h,hs⟩ :=
    include_return_complete A s z source x i B d hk hcap hsrc hx hdepth hfit hw
  obtain ⟨_,j,D,rfl,_,hpres⟩ :=
    include_return_sound A s z source x i B d hk hcap hsrc hx hdepth hfit h hs
  have hindex : value (column indexSlot D.rows)=x.val :=
    (congrArg value (hpres 2 (by decide))).trans hx
  have hquery : value (column querySlot D.rows)=y.val :=
    (congrArg value (hpres 5 (by decide))).trans hy
  obtain ⟨v,V,hv,hf,hs',_⟩ := odd_query_replay q A s z x y j D hk hcap hindex hquery
  have hr := call_after_inclusion q j b D.tape
  obtain ⟨he,hb⟩ := h.sequential includeVertex q.afterOdd includeExit q.afterOddExit
    (fun _ => q.afterOdd.initial) inp 0 (hr.symm ▸ hf) hs (hr.symm ▸ hs')
  exact ⟨w++0::v,q.observeDone A s z x y j b V.tape,by simp; omega,he,hb⟩

end P11.Complexity.WorkTape.TwoTrack.SurveyTape
