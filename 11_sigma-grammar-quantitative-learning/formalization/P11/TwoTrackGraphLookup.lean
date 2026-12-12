import P11.TwoTrackGraphOrigin
import P11.TwoTrackRelativeMatrix

/-! A reusable edge query on the same encoded graph. Repositioning
to the data origin consumes no columns. Two temporary columns hold
the row and column so other live counting registers can survive
each call. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def graphLookup {C : ℕ} (zero counter addend acc : Fin C) :
    Source (7+(3*size C+(size C+4))) 1 :=
  link (origin 3) (relativeQuery zero counter addend acc) (originExit (F:=3))
    (fun _ => (relativeQuery zero counter addend acc).initial)

theorem graph_relative_observation {C N : ℕ} (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (b : ℕ) (u : ℕ → Symbol) :
    mapConfig rightPC (result (C:=C) (graphInput A s t) (graphDataStart s t) (graphOffset row col) b u) =
      relativeQueryObserved (C:=C) (.bit (A row col)) (graphDataAt s t row col) b u := by
  have h : (graphDataStart s t).val+graphOffset row col<graphSize s t+2 := by
    have h' := (graphDataAt s t row col).isLt
    change graphPrefix s t+1+graphOffset row col<_
    change graphPrefix s t+graphOffset row col+1<_ at h'
    omega
  have he : (⟨(graphDataStart s t).val+graphOffset row col,h⟩ : Fin (graphSize s t+2))=
      graphDataAt s t row col := by
    apply Fin.ext
    change graphPrefix s t+1+graphOffset row col=graphPrefix s t+graphOffset row col+1
    omega
  rw [result,dif_pos h]
  dsimp only
  rw [he,graph_read_data]
  rfl

/-- With arbitrary live row and column indices, read that edge from
the encoded graph, regardless of the current input position. The
work head starts at the first payload and returns to the left
delimiter; only the two temporary columns may change. -/
theorem graph_lookup_replay {C N : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=N) (ha : value (column acc w)=col.val)
    (hcap : graphSize s t<2^w.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) w) (hm : tape (b+1+C*w.length)=marker) :
    let input := graphInput A s t
    let M := graphLookup zero counter addend acc
    let start := mapConfig leftPC (originStart (F:=3) i (b+1) tape)
    let strideCost := 4*(C*w.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤ i.val+graphPrefix s t+3+1+(2*row.val+1)*strideCost+1+(graphOffset row col+1)*strideCost ∧
      BoundedTrace M input (b+1+C*w.length) start as ∧
      read (step M input) start as=
        mapConfig rightPC (relativeQueryObserved (C:=C) (.bit (A row col)) (graphDataAt s t row col) b u) ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      (∀ p, p≠counter → p≠acc → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  let input := graphInput A s t
  let fields := graph_fields A s t (0 : Fin 3) 1 2
  have hgo : value (column acc w)+value (column counter w)*value (column addend w)=graphOffset row col := by
    rw [ha,hc,hk,graphOffset_value]
    ring
  have hfit : value (column acc w)+value (column counter w)*value (column addend w)<2^w.length := by
    rw [hgo]
    have h := (finProdFinEquiv (row,col)).isLt
    apply Nat.lt_trans _ hcap
    unfold graphOffset graphSize
    omega
  obtain ⟨as,haf,he,hs⟩ := origin_first_exit fields i (b+1) tape
    (k:=b+1+C*w.length) (by omega)
  have hf : as.length≤ i.val+graphPrefix s t+3 := by
    simpa only [graphFields,fieldLength,graphPrefix,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
      Nat.add_zero] using haf
  obtain ⟨bs,u,w',hb,hbs,hrb,hw',hlen,hcols,hframe⟩ := relative_query_replay
    zero counter addend acc hzc hza hca hac haa input (graphDataStart s t) b tape w hz hfit hl hw hm
  rw [hgo,hc] at hb
  rw [hgo,graph_relative_observation] at hrb
  let resume := fun (_ : Fin 7) => (relativeQuery zero counter addend acc).initial
  have hp : resumeConfig resume (originResult (F:=3) (graphDataStart s t) (b+1) tape)=
      relativeQueryStart zero counter addend acc (graphDataStart s t) (b+1) tape := rfl
  change FirstExit (origin 3) input (originExit (F:=3)) (originStart i (b+1) tape) as
    (originResult (F:=3) (graphDataStart s t) (b+1) tape) at he
  obtain ⟨htrace,hr⟩ := he.chain_bounded (origin 3) (relativeQuery zero counter addend acc)
    (originExit (F:=3)) resume input (0 : Fin 1) hs (hp.symm ▸ hbs)
  rw [hp,hrb] at hr
  refine ⟨as++0::bs,u,w',?_,htrace,hr,hw',hlen,hcols,hframe⟩
  rw [List.length_append,List.length_cons]
  omega

/-- With arbitrary live row and column indices, read that edge from
the encoded graph, regardless of the current input position. The
work head starts at the first payload and returns to the left
delimiter; only the two temporary columns may change. -/
theorem compiled_graph_lookup {C N : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (A : Fin N → Fin N → Bool) (s t row col : Fin N)
    (i : Fin (graphSize s t+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=N) (ha : value (column acc w)=col.val)
    (hcap : graphSize s t<2^w.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) w) (hm : tape (b+1+C*w.length)=marker) :
    let input := graphInput A s t
    let M := compile (graphLookup zero counter addend acc)
    let start := encode (mapConfig leftPC (originStart (F:=3) i (b+1) tape))
    let strideCost := 4*(C*w.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤4*(i.val+graphPrefix s t+3+1+(2*row.val+1)*strideCost+1+(graphOffset row col+1)*strideCost) ∧
      Within M input (2*(b+1+C*w.length)+1) start as ∧
      read (unboundedStep M input) start as=
        encode (mapConfig rightPC (relativeQueryObserved (C:=C) (.bit (A row col)) (graphDataAt s t row col) b u)) ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      (∀ p, p≠counter → p≠acc → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  obtain ⟨as,u,w',hf,hs,hr,hu,hlen,hcols,hframe⟩ :=
    graph_lookup_replay zero counter addend acc hzc hza hca hac haa
      A s t row col i b tape w hz hc hk ha hcap hl hw hm
  refine ⟨expand as,u,w',?_,hs.expand,?_,hu,hlen,hcols,hframe⟩
  · rw [Counter.expand_length]
    exact Nat.mul_le_mul_left _ hf
  · rw [read_expand,hr]

end P11.Complexity.WorkTape.TwoTrack.Wide
