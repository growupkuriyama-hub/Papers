import P11.TwoTrackComputedQuery
import P11.TwoTrackDeterministicCall

/-! Return from a matrix query to a caller selected by the observed
bit. Only the two actual observation states signal a return. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

abbrev querySize (C : ℕ) := 3*size C+(size C+(2+(2+(size C+4))))

def queryPC {C : ℕ} (x : Bool) : Fin (querySize C) :=
  rightPC (rightPC (rightPC (rightPC (rightPC (Counter.symbolPC (.bit x))))))

private theorem rightPC_injective {q r : ℕ} : Function.Injective (rightPC (q:=q) (r:=r)) := by
  intro a b h
  exact Sum.inr.inj (finSumFinEquiv.injective h)

theorem queryPC_injective {C : ℕ} : Function.Injective (queryPC (C:=C)) := by
  intro a b h
  have h' := rightPC_injective (rightPC_injective (rightPC_injective
    (rightPC_injective (rightPC_injective h))))
  cases a <;> cases b <;> simp [Counter.symbolPC] at h' ⊢

def queryExit {C : ℕ} (p : Fin (querySize C)) : Bool :=
  decide (p=queryPC (C:=C) true ∨ p=queryPC (C:=C) false)

def queryResume {C r : ℕ} (onBit : Bool → Fin r) (p : Fin (querySize C)) : Fin r :=
  onBit (decide (p=queryPC (C:=C) true))

@[simp] theorem queryResume_pc {C r : ℕ} (onBit : Bool → Fin r) (x : Bool) :
    queryResume onBit (queryPC (C:=C) x)=onBit x := by
  cases x
  · have hn : queryPC (C:=C) false≠queryPC (C:=C) true :=
      fun h => Bool.false_ne_true (queryPC_injective h)
    simp [queryResume,hn]
  · simp [queryResume]

def queryObserved {C n : ℕ} (x : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (querySize C) n := some (some (queryPC (C:=C) x,i,b,t))

@[simp] theorem queryObserved_exits {C n : ℕ} (x : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    atExit (queryExit (C:=C)) (queryObserved x i b t)=true := by
  cases x <;> simp [queryObserved,atExit,queryExit]

theorem query_observation_holds {C n : ℕ} (zero counter addend acc scratch : Fin C)
    (input : Fin n → Bool) (x : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) (a : Fin 1) :
    step (computedQuery zero counter addend acc scratch) input (queryObserved x i b t) a=
      queryObserved x i b t := by
  change _ = mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
    (mapConfig rightPC (observed (C:=C) (.bit x) i b t))))
  change step (computedQuery zero counter addend acc scratch) input
    (mapConfig rightPC (mapConfig rightPC (mapConfig rightPC
      (mapConfig rightPC (observed (C:=C) (.bit x) i b t))))) a=_
  simp only [computedQuery,lookup,shifted,absolute,link_second_step]
  have h : step (seek zero scratch) input (observed (C:=C) (.bit x) i b t) a =
      observed (C:=C) (.bit x) i b t := by
    simp [step,seek,observed,rightPC,move,moveNat,Counter.put_same]
  rw [h]

private theorem query_exit_stable {C n : ℕ} (zero counter addend acc scratch : Fin C)
    (input : Fin n → Bool) (p : Config (querySize C) n) (a : Fin 1)
    (h : atExit (queryExit (C:=C)) p=true) :
    step (computedQuery zero counter addend acc scratch) input p a=p := by
  rcases p with _ | (_ | ⟨s,i,b,t⟩)
  · cases h
  · cases h
  change queryExit s=true at h
  have hs : s=queryPC (C:=C) true ∨ s=queryPC (C:=C) false := of_decide_eq_true h
  rcases hs with rfl | rfl
  · exact query_observation_holds zero counter addend acc scratch input true i b t a
  · exact query_observation_holds zero counter addend acc scratch input false i b t a

def queryStart {C n : ℕ} (zero counter addend acc : Fin C)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config (querySize C) n :=
  mapConfig leftPC (driveStart (multiplyAdd zero counter addend acc) 0 i j t)

theorem computed_query_first_exit {C R K : ℕ} (zero counter addend acc scratch : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (hzs : zero≠scratch) (m : Fin R → Fin K → Bool) (row : Fin R) (col : Fin K)
    (i : Fin (R*K+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=K) (ha : value (column acc w)=col.val+1)
    (hcap : R*K<2^w.length) (hl : tape b=marker) (hw : Rows tape (b+1) w)
    (hm : tape (b+1+C*w.length)=marker) :
    let M := computedQuery zero counter addend acc scratch
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol) (w' : List (Row C)),
      FirstExit M (flatMatrix m) (queryExit (C:=C)) (queryStart zero counter addend acc i (b+1) tape) as
        (queryObserved (m row col) (matrixPosition row col) b u) ∧
      BoundedTrace M (flatMatrix m) (b+1+C*w.length) (queryStart zero counter addend acc i (b+1) tape) as ∧
      Rows u (b+1) w' ∧ w'.length=w.length ∧
      (∀ p, p≠counter → p≠acc → p≠scratch → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) := by
  obtain ⟨as,u,w',_,hs,hr,hu,hlen,_,hp,ho⟩ :=
    computed_query_replay zero counter addend acc scratch hzc hza hca hac haa hzs
      m row col i b tape w hz hc hk ha hcap hl hw hm
  let M := computedQuery zero counter addend acc scratch
  let p := queryStart zero counter addend acc i (b+1) tape
  let q := queryObserved (C:=C) (m row col) (matrixPosition row col) b u
  change read (step M (flatMatrix m)) p as=q at hr
  have he : atExit queryExit (read (step M (flatMatrix m)) p as)=true := by
    rw [hr]
    exact queryObserved_exits ..
  obtain ⟨z,_,hz',hb⟩ := bounded_first_exit_of_completed M (flatMatrix m) queryExit
    (query_exit_stable zero counter addend acc scratch (flatMatrix m)) p as he hs
  rw [hr] at hz'
  exact ⟨z,u,w',hz',hb,hu,hlen,hp,ho⟩

def queryCall {C r c : ℕ} (zero counter addend acc scratch : Fin C)
    (N : Source r c) (onBit : Bool → Fin r) : Source (querySize C+r) c :=
  link (singleChoice (computedQuery zero counter addend acc scratch) c) N queryExit (queryResume onBit)

/-- Exact bounded acceptance for a nondeterministic caller. The
returned bit selects its initial control, both observed heads are
preserved, and arbitrary choices cannot skip the query. -/
theorem compiled_query_call_iff {C R K r c k : ℕ} (zero counter addend acc scratch : Fin C)
    (hzc : zero≠counter) (hza : zero≠acc) (hca : counter≠acc) (hac : addend≠counter) (haa : addend≠acc)
    (hzs : zero≠scratch) (m : Fin R → Fin K → Bool) (row : Fin R) (col : Fin K)
    (i : Fin (R*K+2)) (b : ℕ) (tape : ℕ → Symbol) (w : List (Row C))
    (hz : value (column zero w)=0) (hc : value (column counter w)=row.val)
    (hk : value (column addend w)=K) (ha : value (column acc w)=col.val+1)
    (hcap : R*K<2^w.length) (hl : tape b=marker) (hw : Rows tape (b+1) w)
    (hm : tape (b+1+C*w.length)=marker) (hspace : b+1+C*w.length≤k)
    (N : Source r c) (onBit : Bool → Fin r) (a : Fin c) :
    let M := compile (queryCall zero counter addend acc scratch N onBit)
    let p := encode (mapConfig leftPC (queryStart zero counter addend acc i (b+1) tape))
    ∃ (u : ℕ → Symbol) (w' : List (Row C)), Rows u (b+1) w' ∧ w'.length=w.length ∧
      (∀ p, p≠counter → p≠acc → p≠scratch → column p w'=column p w) ∧
      (∀ x, x≤b ∨ b+C*w.length<x → u x=tape x) ∧
      let q : Config r (R*K) := some (some (onBit (m row col),matrixPosition row col,b,u))
      ((∃ as, Within M (flatMatrix m) (2*k+1) p as ∧
        read (unboundedStep M (flatMatrix m)) p as=none) ↔
      (∃ as, BoundedTrace N (flatMatrix m) k q as ∧ read (step N (flatMatrix m)) q as=none)) := by
  obtain ⟨as,u,w',he,hs,hu,hlen,hpres,hout⟩ :=
    computed_query_first_exit zero counter addend acc scratch hzc hza hca hac haa hzs
      m row col i b tape w hz hc hk ha hcap hl hw hm
  have hr := compiled_deterministic_call_iff (computedQuery zero counter addend acc scratch)
    N queryExit (queryResume onBit) (flatMatrix m) a he (hs.mono hspace)
  have hc' : resumeConfig (queryResume onBit)
      (queryObserved (C:=C) (m row col) (matrixPosition row col) b u) =
        (some (some (onBit (m row col),matrixPosition row col,b,u)) : Config r (R*K)) := by
    simp [resumeConfig,mapConfig,queryObserved]
  rw [hc'] at hr
  exact ⟨u,w',hu,hlen,hpres,hout,hr⟩

end P11.Complexity.WorkTape.TwoTrack.Wide
