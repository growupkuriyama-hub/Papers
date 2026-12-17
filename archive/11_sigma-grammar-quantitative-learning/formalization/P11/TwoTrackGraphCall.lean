import P11.TwoTrackGraphCountingInterface
import P11.TwoTrackDeterministicCall

/-! Reusable graph lookup as an exact subroutine of arbitrary callers.
Together with the indexed counting interface, this gives the
physical off-diagonal edge gate required by a future census driver. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

abbrev graphLookupSize (C : ℕ) := 7+(3*size C+(size C+4))

def graphReadPC {C : ℕ} (x : Bool) : Fin (graphLookupSize C) :=
  rightPC (rightPC (rightPC (Counter.symbolPC (.bit x))))

private theorem right_injective {q r : ℕ} : Function.Injective (rightPC (q:=q) (r:=r)) :=
  fun _ _ h => Sum.inr.inj (finSumFinEquiv.injective h)

theorem graphReadPC_injective {C : ℕ} : Function.Injective (graphReadPC (C:=C)) := by
  intro a b h
  have h' := right_injective (right_injective (right_injective h))
  cases a <;> cases b <;> simp [Counter.symbolPC] at h' ⊢

def graphLookupExit {C : ℕ} (s : Fin (graphLookupSize C)) : Bool :=
  decide (s=graphReadPC (C:=C) true ∨ s=graphReadPC (C:=C) false)

def graphLookupResume {C r : ℕ} (onBit : Bool → Fin r) (p : Fin (graphLookupSize C)) : Fin r :=
  onBit (decide (p=graphReadPC (C:=C) true))

@[simp] theorem graphLookupResume_pc {C r : ℕ} (onBit : Bool → Fin r) (x : Bool) :
    graphLookupResume onBit (graphReadPC (C:=C) x)=onBit x := by
  cases x
  · have hn : graphReadPC (C:=C) false≠graphReadPC (C:=C) true :=
      fun h => Bool.false_ne_true (graphReadPC_injective h)
    simp [graphLookupResume,hn]
  · simp [graphLookupResume]

def graphReadState {C n : ℕ} (x : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (graphLookupSize C) n := some (some (graphReadPC (C:=C) x,i,b,t))

private theorem graph_read_state_holds {C n : ℕ} (zero counter addend acc : Fin C)
    (input : Fin n → Bool) (x : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin 1) :
    step (graphLookup zero counter addend acc) input (graphReadState x i b t) a=
      graphReadState x i b t := by
  change step (graphLookup zero counter addend acc) input
    (mapConfig rightPC (mapConfig rightPC (observed (C:=C) (.bit x) i b t))) a=_
  change _ = mapConfig rightPC (mapConfig rightPC (observed (C:=C) (.bit x) i b t))
  simp only [graphLookup,relativeQuery,link_second_step]
  have he : step (seek zero acc) input (observed (C:=C) (.bit x) i b t) a=
      observed (C:=C) (.bit x) i b t := by
    simp [step,seek,observed,rightPC,move,moveNat,Counter.put_same]
  rw [he]

private theorem graph_exit_stable {C n : ℕ} (zero counter addend acc : Fin C) (input : Fin n → Bool)
    (p : Config (graphLookupSize C) n) (a : Fin 1) (h : atExit (graphLookupExit (C:=C)) p=true) :
    step (graphLookup zero counter addend acc) input p a=p := by
  rcases p with _ | (_ | ⟨s,i,b,t⟩)
  · cases h
  · cases h
  change graphLookupExit s=true at h
  have hs : s=graphReadPC (C:=C) true ∨ s=graphReadPC (C:=C) false := of_decide_eq_true h
  rcases hs with rfl | rfl
  · exact graph_read_state_holds zero counter addend acc input true i b t a
  · exact graph_read_state_holds zero counter addend acc input false i b t a

theorem graph_lookup_costed_first_exit {C N : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=N) (ha : value (column acc w)=col.val)
    (hcap : graphSize s t<2^w.length) (hl : tape b=marker) (hw : Rows tape (b+1) w)
    (hm : tape (b+1+C*w.length)=marker) :
    let input := graphInput A s t
    let M := graphLookup zero counter addend acc
    let start := mapConfig leftPC (originStart (F:=3) i (b+1) tape)
    let scale := 4*(C*w.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤ i.val+graphPrefix s t+4+(2*row.val+1)*scale+1+(graphOffset row col+1)*scale ∧
      FirstExit M input (graphLookupExit (C:=C)) start as
        (graphReadState (C:=C) (A row col) (graphDataAt s t row col) b u) ∧
      BoundedTrace M input (b+1+C*w.length) start as ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      (∀ p, p≠counter → p≠acc → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  obtain ⟨as,u,w',hf,hs,hr,hu,hlen,hcols,hframe⟩ := graph_lookup_replay
    zero counter addend acc hzc hza hca hac haa A s t row col i b tape w hz hc hk ha hcap hl hw hm
  let p : Config (graphLookupSize C) (graphSize s t) := mapConfig leftPC (originStart (F:=3) i (b+1) tape)
  let M := graphLookup zero counter addend acc
  let v := graphReadState (C:=C) (A row col) (graphDataAt s t row col) b u
  change read (step M (graphInput A s t)) p as=v at hr
  have hv : atExit (graphLookupExit (C:=C)) (read (step M (graphInput A s t)) p as)=true := by
    rw [hr]
    dsimp [v,graphReadState,atExit,graphLookupExit]
    cases A row col <;> simp
  obtain ⟨xs,hx,he,hb⟩ := bounded_first_exit_of_completed M (graphInput A s t) graphLookupExit
    (graph_exit_stable zero counter addend acc (graphInput A s t)) p as hv hs
  rw [hr] at he
  exact ⟨xs,u,w',by omega,he,hb,hu,hlen,hcols,hframe⟩

theorem graph_lookup_first_exit {C N : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=N) (ha : value (column acc w)=col.val)
    (hcap : graphSize s t<2^w.length) (hl : tape b=marker) (hw : Rows tape (b+1) w)
    (hm : tape (b+1+C*w.length)=marker) :
    let input := graphInput A s t
    let M := graphLookup zero counter addend acc
    let start := mapConfig leftPC (originStart (F:=3) i (b+1) tape)
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      FirstExit M input (graphLookupExit (C:=C)) start as
        (graphReadState (C:=C) (A row col) (graphDataAt s t row col) b u) ∧
      BoundedTrace M input (b+1+C*w.length) start as ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      (∀ p, p≠counter → p≠acc → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  obtain ⟨as,u,w',_,he,hb,hu,hlen,hcols,hframe⟩ := graph_lookup_costed_first_exit
    zero counter addend acc hzc hza hca hac haa A s t row col i b tape w hz hc hk ha hcap hl hw hm
  exact ⟨as,u,w',he,hb,hu,hlen,hcols,hframe⟩


def graphEdgeCall {C r c : ℕ} (zero counter addend acc : Fin C)
    (N : Source r c) (onBit : Bool → Fin r) : Source (graphLookupSize C+r) c :=
  link (singleChoice (graphLookup zero counter addend acc) c) N graphLookupExit (graphLookupResume onBit)

/-- The exact subroutine contract for off-diagonal adjacency queries
in the indexed counting interface. The caller starts with the
observed bit in control and no live columns altered except the two
designated temporaries. -/
theorem compiled_graph_edge_call_iff {C N r c k : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=N) (ha : value (column acc w)=col.val)
    (hcap : graphSize s t<2^w.length) (hl : tape b=marker) (hw : Rows tape (b+1) w)
    (hm : tape (b+1+C*w.length)=marker) (hspace : b+1+C*w.length≤k)
    (M : Source r c) (onBit : Bool → Fin r) (a : Fin c) :
    let Q := compile (graphEdgeCall zero counter addend acc M onBit)
    let p₀ := encode (mapConfig leftPC (mapConfig leftPC (originStart (F:=3) i (b+1) tape)))
    let input := graphInput A s t
    ∃ (u : ℕ → Symbol) (w' : List (Row C)), Rows u (b+1) w' ∧ w'.length=w.length ∧
      (∀ p, p≠counter → p≠acc → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) ∧
      let q : Config r (graphSize s t) := some (some (onBit (A row col),graphDataAt s t row col,b,u))
      ((∃ as, Within Q input (2*k+1) p₀ as ∧ read (unboundedStep Q input) p₀ as=none) ↔
      (∃ as, BoundedTrace M input k q as ∧ read (step M input) q as=none)) := by
  obtain ⟨as,u,w',he,hs,hu,hlen,hc',hf'⟩ := graph_lookup_first_exit zero counter addend acc
    hzc hza hca hac haa A s t row col i b tape w hz hc hk ha hcap hl hw hm
  have hr := compiled_deterministic_call_iff (graphLookup zero counter addend acc)
    M graphLookupExit (graphLookupResume onBit) (graphInput A s t) a he (hs.mono hspace)
  have hq : resumeConfig (graphLookupResume onBit)
      (graphReadState (C:=C) (A row col) (graphDataAt s t row col) b u) =
        (some (some (onBit (A row col),graphDataAt s t row col,b,u)) : Config r (graphSize s t)) := by
    simp [resumeConfig,mapConfig,graphReadState]
  rw [hq] at hr
  exact ⟨u,w',hu,hlen,hc',hf',hr⟩

end P11.Complexity.WorkTape.TwoTrack.Wide
