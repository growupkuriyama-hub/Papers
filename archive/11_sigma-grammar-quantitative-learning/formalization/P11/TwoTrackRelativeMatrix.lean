import P11.TwoTrackComputedQuery

/-! Compute a matrix offset relative to the input head which already
points at the first data bit. This variant consumes the accumulator
itself, leaving long-lived graph columns separate. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def relativeQuery {C : ℕ} (zero counter addend acc : Fin C) : Source (3*size C+(size C+4)) 1 :=
  link (drive (multiplyAdd zero counter addend acc)) (seek zero acc)
    (nodeExit multiplyDone) (fun _ => (seek zero acc).initial)

def relativeQueryStart {C n : ℕ} (zero counter addend acc : Fin C)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config (3*size C+(size C+4)) n :=
  mapConfig leftPC (driveStart (multiplyAdd zero counter addend acc) 0 i j t)

def relativeQueryObserved {C n : ℕ} (x : InputSymbol) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (3*size C+(size C+4)) n := mapConfig rightPC (observed (C:=C) x i b t)

theorem relative_query_replay {C n : ℕ} (zero counter addend acc : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (input : Fin n → Bool) (i : Fin (n+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0)
    (hfit : value (column acc w)+value (column counter w)*value (column addend w)<2^w.length)
    (hl : tape b=marker) (hw : Rows tape (b+1) w) (hm : tape (b+1+C*w.length)=marker) :
    let M := relativeQuery zero counter addend acc
    let v := value (column acc w)+value (column counter w)*value (column addend w)
    let stepCost := 4*(C*w.length)+3
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      as.length≤(2*value (column counter w)+1)*stepCost+1+(v+1)*stepCost ∧
      BoundedTrace M input (b+1+C*w.length) (relativeQueryStart zero counter addend acc i (b+1) tape) as ∧
      read (step M input) (relativeQueryStart zero counter addend acc i (b+1) tape) as =
        mapConfig rightPC (result (C:=C) input i v b u) ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      (∀ p, p≠counter → p≠acc → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  let D := multiplyAdd zero counter addend acc
  let v := value (column acc w)+value (column counter w)*value (column addend w)
  obtain ⟨ws,ha,hv,hp⟩ := multiplyAdd_until zero counter addend acc hzc hza hca hac haa
    input i w _ rfl hz hfit
  obtain ⟨as,t,ht,hsp,he,htw,htf⟩ := ha.replay b tape hl hw hm
  rw [List.length_replicate] at ht
  change as.length≤(2*value (column counter w)+1)*(4*(C*w.length)+3) at ht
  change (∀ x, x≤b ∨ b+C*w.length<x → t x=tape x) at htf
  have hlen : ws.length=w.length := ha.live.width
  have hl' := (htf b (.inl le_rfl)).trans hl
  have hm' : t (b+1+C*ws.length)=marker := by rw [hlen,htf _ (.inr (by omega)),hm]
  have hz' : value (column zero ws)=0 := by rw [hp zero hzc hza,hz]
  obtain ⟨bs,u,w',hb,hbs,hrb,hrows,hlen',hc,hf⟩ :=
    bank_seek_replay zero acc hza input v i b t ws hv hz' hl' htw hm'
  rw [hlen] at hb hbs hlen'
  let resume := fun (_ : Fin (3*size C)) => (seek zero acc).initial
  have hresume : resumeConfig resume (driveStart D 2 i (b+1) t)=seekStart zero i (b+1) t := rfl
  obtain ⟨hb',hr⟩ := he.chain_bounded (drive D) (seek zero acc)
    (nodeExit multiplyDone) resume input (0 : Fin 1) hsp (hresume.symm ▸ hbs)
  rw [hresume,hrb] at hr
  refine ⟨as++0::bs,u,w',?_,hb',hr,hrows,hlen',?_,?_⟩
  · rw [List.length_append,List.length_cons]
    change as.length+(bs.length+1)≤
      (2*value (column counter w)+1)*(4*(C*w.length)+3)+1+(v+1)*(4*(C*w.length)+3)
    omega
  · intro p hp₁ hp₂
    exact (hc p hp₂).trans (hp p hp₁ hp₂)
  · intro x hx
    exact (hf x (by simpa only [hlen] using hx)).trans (htf x hx)

end P11.Complexity.WorkTape.TwoTrack.Wide
