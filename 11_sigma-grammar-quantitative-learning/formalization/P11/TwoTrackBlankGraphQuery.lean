import P11.TwoTrackGraphWord
import P11.TwoTrackRelativeMatrix

/-! A real blank-binary-tape query on a graph word. Decode the graph
header into row width, source and target, and use the first data
cell as the origin for the relative adjacency address. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

private def zeroCol : Fin 8 := 1
private def widthCol : Fin 8 := 2
private def rowCol : Fin 8 := 3
private def accCol : Fin 8 := 4
private def cols : List (Fin 8) := [widthCol,rowCol,accCol]

abbrev blankGraphSize :=
  RowStride.sizeN 3 7+(2+(8+2)+headerSize cols)+(3*size 8+(size 8+4))

def blankGraphQuery : Source blankGraphSize 1 :=
  link (bootHeader 3 zeroCol cols) (relativeQuery zeroCol rowCol widthCol accCol)
    (bootHeaderExit 3 cols) (fun _ => (relativeQuery zeroCol rowCol widthCol accCol).initial)

private theorem graph_relative_result {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N)
    (u : ℕ → Symbol) :
    mapConfig rightPC (result (C:=8) (graphInput A s t) (graphDataStart s t) (graphOffset s t) 7 u) =
      relativeQueryObserved (C:=8) (.bit (A s t)) (graphDataAt s t s t) 7 u := by
  have h : (graphDataStart s t).val+graphOffset s t<graphSize s t+2 := by
    have h' := (graphDataAt s t s t).isLt
    change graphPrefix s t+1+graphOffset s t<_
    change graphPrefix s t+graphOffset s t+1<_ at h'
    omega
  have he : (⟨(graphDataStart s t).val+graphOffset s t,h⟩ : Fin (graphSize s t+2))=
      graphDataAt s t s t := by
    apply Fin.ext
    change graphPrefix s t+1+graphOffset s t=graphPrefix s t+graphOffset s t+1
    omega
  rw [result,dif_pos h]
  dsimp only
  rw [he,graph_read_data]
  rfl

/-- From the initially blank binary tape, compute the data bit for the
edge from the encoded source to the encoded target. Input dimensions,
vertices and register widths are data, not control parameters. All
physical prefixes stay within the original logarithmic workspace. -/
theorem compiled_blank_graph_query {N : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N) :
    let n := graphSize s t
    let W := Length.width n
    let input := graphInput A s t
    let fs := graphFields widthCol rowCol accCol s t
    let M := compile blankGraphQuery
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row 8)),
      as.length≤4*(64*(n*(2*W+4)+3)+n+14+headerSteps W fs
        +1+(2*s.val+1)*(4*(8*W)+3)+1+(graphOffset s t+1)*(4*(8*W)+3)) ∧
      Within M input (2*RowStride.maxIndex (W+1) 3+1) (unboundedStart M) as ∧
      read (unboundedStep M input) (unboundedStart M) as=
        encode (mapConfig rightPC (relativeQueryObserved (C:=8) (.bit (A s t)) (graphDataAt s t s t) 7 u)) ∧
      Rows u 8 w' ∧ w'.length=W ∧
      value (column (0 : Fin 8) w')=n ∧ value (column zeroCol w')=0 ∧ value (column widthCol w')=N := by
  let n := graphSize s t
  let W := Length.width n
  let k := RowStride.maxIndex (W+1) 3
  let fs := graphFields widthCol rowCol accCol s t
  let input := graphInput A s t
  have hzero : ∀ f ∈ fs, zeroCol≠f.1 := by
    intro f hf
    simp only [fs,graphFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · change zeroCol≠widthCol; decide
    · change zeroCol≠rowCol; decide
    · change zeroCol≠accCol; decide
  have hn : ∀ f ∈ fs, f.1.val≠0 := by
    intro f hf
    simp only [fs,graphFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · change widthCol.val≠0; decide
    · change rowCol.val≠0; decide
    · change accCol.val≠0; decide
  obtain ⟨as,u,w,ha,he,hs,hw,hlen,hl,hm,hv⟩ :=
    boot_header_first_exit 3 zeroCol (by decide) input
      (graph_fields A s t widthCol rowCol accCol) hzero hn
  change w.length=W at hlen
  change as.length≤64*(n*(2*W+4)+3)+n+14+headerSteps W fs at ha
  have h0 : value (column (0 : Fin 8) w)=n := by
    rw [hv]
    simp [fs,graphFields,headerSum,widthCol,rowCol,accCol,n]
  have hz : value (column zeroCol w)=0 := by
    rw [hv]
    simp [fs,graphFields,headerSum,widthCol,rowCol,accCol,zeroCol]
  have hwidth : value (column widthCol w)=N := by
    rw [hv]
    simp [fs,graphFields,headerSum,widthCol,rowCol,accCol,n]
  have hrow : value (column rowCol w)=s.val := by
    rw [hv]
    simp [fs,graphFields,headerSum,widthCol,rowCol,accCol,n]
  have hacc : value (column accCol w)=t.val := by
    rw [hv]
    simp [fs,graphFields,headerSum,widthCol,rowCol,accCol,n]
  have hvo : value (column accCol w)+value (column rowCol w)*value (column widthCol w)=graphOffset s t := by
    rw [hacc,hrow,hwidth,graphOffset_value]
    ring
  have hfit : value (column accCol w)+value (column rowCol w)*value (column widthCol w)<2^w.length := by
    rw [hvo,hlen]
    have hp := (finProdFinEquiv (s,t)).isLt
    apply Nat.lt_trans _ (Length.fits_width n)
    change graphOffset s t<n
    unfold graphOffset n graphSize
    omega
  have hm' : u (7+1+8*w.length)=marker := by rw [hlen]; exact hm
  obtain ⟨bs,v,w',hb,hbs,hrb,hw',hlen',hp,hframe⟩ := relative_query_replay
    zeroCol rowCol widthCol accCol (by decide) (by decide) (by decide) (by decide) (by decide)
    input (graphDataStart s t) 7 u w hz hfit hl hw hm'
  rw [hvo,hrow,hlen] at hb
  rw [hvo] at hrb
  change read (step (relativeQuery zeroCol rowCol widthCol accCol) input)
    (relativeQueryStart zeroCol rowCol widthCol accCol (graphDataStart s t) 8 u) bs =
      mapConfig rightPC (result (C:=8) (graphInput A s t) (graphDataStart s t) (graphOffset s t) 7 v) at hrb
  rw [graph_relative_result] at hrb
  have hk : 7+1+8*w.length≤k := by
    have h₁ := RowStride.maxIndex_cells (W+1) 3
    change k+1=8*(W+1+1) at h₁
    rw [hlen]
    omega
  let Q := relativeQuery zeroCol rowCol widthCol accCol
  let B := bootHeader 3 zeroCol cols
  change FirstExit B input (bootHeaderExit 3 cols) (initial B) as
    (mapConfig rightPC (mapConfig rightPC (headerResult cols (graphDataStart s t) 8 u))) at he
  change BoundedTrace B input k (initial B) as at hs
  let resume := fun (_ : Fin (RowStride.sizeN 3 7+(2+(8+2)+headerSize cols))) => Q.initial
  have hresume : resumeConfig resume (mapConfig rightPC (mapConfig rightPC
      (headerResult cols (graphDataStart s t) 8 u))) =
        relativeQueryStart zeroCol rowCol widthCol accCol (graphDataStart s t) 8 u := rfl
  obtain ⟨ht,hr⟩ := he.chain_bounded B Q (bootHeaderExit 3 cols) resume input
    (0 : Fin 1) hs (hresume.symm ▸ hbs.mono hk)
  rw [hresume,hrb] at hr
  refine ⟨expand (as++0::bs),v,w',?_,?_,?_,hw',hlen'.trans hlen,?_,?_,?_⟩
  · rw [Counter.expand_length,List.length_append,List.length_cons]
    change 4*(as.length+(bs.length+1))≤
      4*(64*(n*(2*W+4)+3)+n+14+headerSteps W fs+1+(2*s.val+1)*(4*(8*W)+3)+1+(graphOffset s t+1)*(4*(8*W)+3))
    omega
  · have hb := ht.expand
    change Within (compile blankGraphQuery) input (2*k+1) (encode (mapConfig leftPC (initial B)))
      (expand (as++0::bs)) at hb
    rw [show mapConfig leftPC (initial (n:=n) B)=initial blankGraphQuery from rfl,encode_initial] at hb
    exact hb
  · rw [←encode_initial,read_expand]
    exact congrArg encode hr
  · rw [hp 0 (by decide) (by decide),h0]
  · rw [hp zeroCol (by decide) (by decide),hz]
  · rw [hp widthCol (by decide) (by decide),hwidth]

end P11.Complexity.WorkTape.TwoTrack.Wide
