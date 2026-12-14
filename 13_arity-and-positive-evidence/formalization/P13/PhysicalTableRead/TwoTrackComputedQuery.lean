import P13.PhysicalTableRead.TwoTrackMatrixAddress
import P13.PhysicalTableRead.TwoTrackDriverFirstExit

/-! Execute address arithmetic and the input query as one physical
program. The arithmetic continuation is a real bounded first exit,
so a padded trace cannot re-enter the address calculator. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def computedQuery {C : ℕ} (zero counter addend acc scratch : Fin C) :
    Source (3*size C+(size C+(2+(2+(size C+4))))) 1 :=
  link (drive (multiplyAdd zero counter addend acc)) (lookup zero acc scratch)
    (nodeExit multiplyDone) (fun _ => (lookup zero acc scratch).initial)

/-- The caller supplies a well-formed bank with row i, row width K,
and column j+1 in designated work columns. This is the bounded source trace of the whole query. -/
theorem computed_query_replay {C R K : ℕ} (zero counter addend acc scratch : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (hzs : zero≠scratch) (m : Fin R → Fin K → Bool) (row : Fin R) (col : Fin K)
    (i : Fin (R*K+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=K) (ha : value (column acc w)=col.val+1)
    (hcap : R*K<2^w.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) w) (hm : tape (b+1+C*w.length)=marker) :
    let D := multiplyAdd zero counter addend acc
    let M := computedQuery zero counter addend acc scratch
    let v := matrixAddress row col
    let stepCost := 4*(C*w.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤(2*row.val+1)*stepCost+1+4*(C*w.length)+i.val+7+(v+1)*stepCost ∧
      BoundedTrace M (flatMatrix m) (b+1+C*w.length)
        (mapConfig leftPC (driveStart D 0 i (b+1) tape)) as ∧
      read (step M (flatMatrix m))
        (mapConfig leftPC (driveStart D 0 i (b+1) tape)) as =
          mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
            (mapConfig rightPC (observed (C:=C) (.bit (m row col)) (matrixPosition row col) b u)))) ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      (acc≠scratch → value (column acc w')=v) ∧
      (∀ p, p≠counter → p≠acc → p≠scratch → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  let input := flatMatrix m
  let D := multiplyAdd zero counter addend acc
  let v := matrixAddress row col
  have he : value (column acc w)+value (column counter w)*value (column addend w)=v := by
    rw [ha,hc,hk]
    change _=matrixAddress row col
    rw [matrixAddress_value]
    ring
  have hf : value (column acc w)+value (column counter w)*value (column addend w)<2^w.length := by
    rw [he]
    exact (matrixAddress_le row col).trans_lt hcap
  obtain ⟨ws,ha₀,hv,ho⟩ := multiplyAdd_until zero counter addend acc hzc hza hca hac haa
    input i w _ rfl hz hf
  obtain ⟨as,t,ht,hsp,hfirst,htw,htf⟩ := ha₀.replay b tape hl hw hm
  rw [List.length_replicate,hc] at ht
  change as.length≤(2*row.val+1)*(4*(C*w.length)+3) at ht
  change (∀ x, x≤b ∨ b+C*w.length<x → t x=tape x) at htf
  have hlen : ws.length=w.length := ha₀.live.width
  have hl' := (htf b (.inl le_rfl)).trans hl
  have hm' : t (b+1+C*ws.length)=marker := by rw [hlen,htf _ (.inr (by omega)),hm]
  have hz' : value (column zero ws)=0 := by rw [ho zero hzc hza,hz]
  have ha' : value (column acc ws)=v := hv.trans he
  obtain ⟨bs,u,w',hb,hbs,hrb,hws',hlen',hp,hframe⟩ :=
    lookup_replay zero acc scratch hzs input i b t ws hz' hl' htw hm'
  rw [hlen,ha'] at hb
  rw [hlen] at hbs hlen'
  rw [ha'] at hrb
  have hout := matrix_lookup_result (C:=C) m row col b u
  change lookupResult (C:=C) input v b u=_ at hout
  rw [hout] at hrb
  let resume := fun (_ : Fin (3*size C)) => (lookup zero acc scratch).initial
  have hresume : resumeConfig resume (driveStart D 2 i (b+1) t)=lookupStart acc i (b+1) t := rfl
  obtain ⟨hf',hr⟩ := hfirst.chain_bounded (drive D) (lookup zero acc scratch)
    (nodeExit multiplyDone) resume input (0 : Fin 1) hsp (hresume.symm ▸ hbs)
  rw [hresume,hrb] at hr
  refine ⟨as++0::bs,u,w',?_,hf',hr,hws',hlen',?_,?_,?_⟩
  · rw [List.length_append,List.length_cons]
    change as.length+(bs.length+1)≤
      (2*row.val+1)*(4*(C*w.length)+3)+1+4*(C*w.length)+i.val+7+(v+1)*(4*(C*w.length)+3)
    omega
  · intro he
    rw [hp acc he,ha']
  · intro p hp₁ hp₂ hp₃
    exact (hp p hp₃).trans (ho p hp₁ hp₂)
  · intro x hx
    exact (hframe x (by simpa only [hlen] using hx)).trans (htf x hx)

/-- The caller supplies a well-formed bank with row i, row width K,
and column j+1 in designated work columns. The single compiled
machine computes the index and reads the actual matrix bit. -/
theorem compiled_computed_query {C R K : ℕ} (zero counter addend acc scratch : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (hzs : zero≠scratch) (m : Fin R → Fin K → Bool) (row : Fin R) (col : Fin K)
    (i : Fin (R*K+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=K) (ha : value (column acc w)=col.val+1)
    (hcap : R*K<2^w.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) w) (hm : tape (b+1+C*w.length)=marker) :
    let D := multiplyAdd zero counter addend acc
    let M := computedQuery zero counter addend acc scratch
    let v := matrixAddress row col
    let stepCost := 4*(C*w.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤4*((2*row.val+1)*stepCost+1+4*(C*w.length)+i.val+7+(v+1)*stepCost) ∧
      Within (compile M) (flatMatrix m) (2*(b+1+C*w.length)+1)
        (encode (mapConfig leftPC (driveStart D 0 i (b+1) tape))) as ∧
      read (unboundedStep (compile M) (flatMatrix m))
        (encode (mapConfig leftPC (driveStart D 0 i (b+1) tape))) as =
          encode (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
            (mapConfig rightPC (observed (C:=C) (.bit (m row col)) (matrixPosition row col) b u))))) ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      (acc≠scratch → value (column acc w')=v) ∧
      (∀ p, p≠counter → p≠acc → p≠scratch → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  obtain ⟨z,u,w',ht,hs,hr,hu,hlen,hv,hp,ho⟩ :=
    computed_query_replay zero counter addend acc scratch hzc hza hca hac haa hzs
      m row col i b tape w hz hc hk ha hcap hl hw hm
  refine ⟨expand z,u,w',?_,hs.expand,?_,hu,hlen,hv,hp,ho⟩
  · rw [Counter.expand_length]
    exact Nat.mul_le_mul_left _ ht
  · rw [read_expand,hr]

end P11.Complexity.WorkTape.TwoTrack.Wide
