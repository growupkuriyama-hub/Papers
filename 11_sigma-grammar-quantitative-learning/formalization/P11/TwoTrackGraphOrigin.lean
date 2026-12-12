import P11.TwoTrackGraphWord

/-! Recover the first adjacency-data position without changing the
register bank. The machine rewinds input and skips a fixed number
of unary fields using finite control alone. -/
namespace P11.Complexity.WorkTape.TwoTrack.Wide

open P11.FixedTyping.LabelledGraph
open Counter (rewindInput rewindExit rewindConfig)

def skipHeader (F : ℕ) : Source (F+2) 1 where
  initial := 0
  action p x b _ :=
    if p.val=0 then
      if x=.leftEnd then .next ⟨1,by omega⟩ b .right .stay else .reject
    else if h : p.val≤F then
      match x with
      | .bit true => .next p b .right .stay
      | .bit false => .next ⟨p.val+1,by omega⟩ b .right .stay
      | _ => .reject
    else .next p b .stay .stay

def skipExit {F : ℕ} (p : Fin (F+2)) : Bool := decide (p.val=F+1)
def skipAt {F n : ℕ} (p : Fin (F+2)) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config (F+2) n :=
  some (some (p,i,j,t))
def skipEnd (F : ℕ) : Fin (F+2) := ⟨F+1,by omega⟩

private theorem one_right {n : ℕ} {i j : Fin (n+2)} (h : j.val=i.val+1) : move .right i=some j := by
  have hp : i.val+1<n+2 := h ▸ j.isLt
  simp only [move,dif_pos hp,Option.some.injEq]
  exact Fin.ext h.symm

private theorem skip_field {n F k : ℕ} (input : Fin n → Bool)
    (p : Fin (F+2)) (hp₀ : p.val≠0) (hp₁ : p.val≤F)
    (i stop : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (hj : j≤k)
    (v : ℕ) (h : UnaryField input i stop v) :
    Replay (skipHeader F) input k 0 (v+1)
      (skipAt p i j t) (skipAt (⟨p.val+1,by omega⟩ : Fin (F+2)) stop j t) := by
  induction v generalizing i with
  | zero =>
    obtain ⟨hpos,_,hf⟩ := h
    have hx : readInput input i=.bit false := Seen.at_position (by simpa using hf)
    have hm : move .right i=some stop := one_right (by omega)
    have hs : step (skipHeader F) input (skipAt p i j t) 0=
        skipAt (⟨p.val+1,by omega⟩ : Fin (F+2)) stop j t := by
      simp only [step,skipHeader,skipAt,if_neg hp₀,dif_pos hp₁,hx,hm,moveNat,Counter.put_same]
    exact Replay.push hj hs (Replay.stop hj)
  | succ v ih =>
    obtain ⟨hpos,hone,hf⟩ := h
    have hx : readInput input i=.bit true := Seen.at_position (by simpa using hone 0 (by omega))
    let i' : Fin (n+2) := ⟨i.val+1,by have := stop.isLt; omega⟩
    have hm : move .right i=some i' := one_right rfl
    have hs : step (skipHeader F) input (skipAt p i j t) 0=skipAt p i' j t := by
      simp only [step,skipHeader,skipAt,if_neg hp₀,dif_pos hp₁,hx,hm,moveNat,Counter.put_same]
    have hh : UnaryField input i' stop v := by
      refine ⟨by dsimp [i']; omega,?_,?_⟩
      · intro r hr
        have he := hone (r+1) (by omega)
        rwa [show i.val+(r+1)=i'.val+r by dsimp [i']; omega] at he
      · rwa [show i.val+(v+1)=i'.val+v by dsimp [i']; omega] at hf
    exact Replay.push hj hs (ih i' hh)

private theorem skip_suffix {C n F k : ℕ} {input : Fin n → Bool}
    {i stop : Fin (n+2)} {fs : List (Fin C×ℕ)} (h : FieldSequence input i fs stop)
    (p : Fin (F+2)) (hp : p.val+fs.length=F+1) (h₀ : 0<p.val)
    (j : ℕ) (t : ℕ → Symbol) (hj : j≤k) :
    Replay (skipHeader F) input k 0 (fieldLength fs) (skipAt p i j t) (skipAt (skipEnd F) stop j t) := by
  induction h generalizing p with
  | nil i =>
    have he : p=skipEnd F := by
      apply Fin.ext
      change p.val=F+1
      simpa using hp
    subst p
    exact Replay.stop hj
  | @cons i z stop f fs ha _ ih =>
    have hp₁ : p.val≤F := by simp only [List.length_cons] at hp; omega
    let q : Fin (F+2) := ⟨p.val+1,by omega⟩
    have hs := skip_field input p (Nat.ne_of_gt h₀) hp₁ i z j t hj f.2 ha
    change Replay _ _ _ _ (f.2+1) (skipAt p i j t) (skipAt q z j t) at hs
    have ht := ih q (by dsimp [q]; simp only [List.length_cons] at hp; omega) (by dsimp [q]; omega)
    exact hs.join ht

private theorem skip_stable {n F : ℕ} (input : Fin n → Bool)
    (p : Config (F+2) n) (a : Fin 1) (h : atExit skipExit p=true) :
    step (skipHeader F) input p a=p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · cases h
  · cases h
  change decide (s.val=F+1)=true at h
  have he : s.val=F+1 := of_decide_eq_true h
  have hs : s=skipEnd F := Fin.ext he
  subst s
  simp [step,skipHeader,skipEnd,move,moveNat,Counter.put_same]

private theorem skip_from_left {C n k : ℕ} {input : Fin n → Bool} {stop : Fin (n+2)}
    {fs : List (Fin C×ℕ)} (h : FieldSequence input 1 fs stop)
    (j : ℕ) (t : ℕ → Symbol) (hj : j≤k) :
    ∃ as : List (Fin 1), as.length≤fieldLength fs+1 ∧
      FirstExit (skipHeader fs.length) input skipExit (skipAt 0 0 j t) as
        (skipAt (skipEnd fs.length) stop j t) ∧
      BoundedTrace (skipHeader fs.length) input k (skipAt 0 0 j t) as := by
  have hn : (1 : Fin (n+2)).val=1 := by
    simp [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : 1<n+2)]
  have hfs : (1 : Fin (fs.length+2)).val=1 := by
    simp [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : 1<fs.length+2)]
  have hm : move .right (0 : Fin (n+2))=some (1 : Fin (n+2)) := by
    apply one_right
    simp [hn]
  have hleft : readInput input (0 : Fin (n+2))=.leftEnd := by simp [readInput]
  have hpc : (⟨1,by omega⟩ : Fin (fs.length+2))=1 := Fin.ext hfs.symm
  have hs : step (skipHeader fs.length) input (skipAt 0 0 j t) 0=skipAt 1 (1 : Fin (n+2)) j t := by
    simp only [step,skipHeader,skipAt,Fin.val_zero,if_true,hleft,hm,moveNat,Counter.put_same,hpc]
  have hr := skip_suffix h (1 : Fin (fs.length+2)) (by rw [hfs]; omega) (by rw [hfs]; omega) j t hj
  have htrace := Replay.push hj hs hr
  have he : atExit skipExit (read (step (skipHeader fs.length) input)
        (skipAt 0 0 j t) (List.replicate (fieldLength fs+1) 0))=true := by
    rw [htrace.exec]
    simp [skipAt,atExit,skipExit,skipEnd]
  obtain ⟨as,ha,h₁,h₂⟩ := bounded_first_exit_of_completed (skipHeader fs.length) input skipExit
    (skip_stable input) _ _ he htrace.space
  rw [htrace.exec] at h₁
  rw [List.length_replicate] at ha
  exact ⟨as,ha,h₁,h₂⟩

def origin (F : ℕ) : Source (2+(F+2)) 1 :=
  link rewindInput (skipHeader F) rewindExit (fun _ => (skipHeader F).initial)
def originExit {F : ℕ} : Fin (2+(F+2)) → Bool := finalExit (skipExit (F:=F))
def originStart {F n : ℕ} (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config (2+(F+2)) n :=
  mapConfig leftPC (rewindConfig 0 i j t)
def originResult {F n : ℕ} (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) : Config (2+(F+2)) n :=
  mapConfig rightPC (skipAt (skipEnd F) i j t)

theorem origin_first_exit {C n k : ℕ} {input : Fin n → Bool} {stop : Fin (n+2)}
    {fs : List (Fin C×ℕ)} (h : FieldSequence input 1 fs stop)
    (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (hj : j≤k) :
    ∃ as : List (Fin 1), as.length≤ i.val+fieldLength fs+3 ∧
      FirstExit (origin fs.length) input originExit (originStart i j t) as (originResult stop j t) ∧
      BoundedTrace (origin fs.length) input k (originStart i j t) as := by
  let as := List.replicate (i.val+1) (0 : Fin 1)
  have he := Counter.rewind_first_exit input i j t
  have hs := rewind_bound input (rewindConfig 0 i j t) hj as
  obtain ⟨bs,hb,he',hs'⟩ := skip_from_left h j t hj
  obtain ⟨hp,hq⟩ := he.sequential rewindInput (skipHeader fs.length) rewindExit skipExit
    (fun _ => (skipHeader fs.length).initial) input (0 : Fin 1) he' hs hs'
  refine ⟨as++0::bs,?_,hp,hq⟩
  simp only [as,List.length_append,List.length_cons,List.length_replicate]
  omega

/-- The physical graph routine repositions the input head to the
matrix origin from any starting input head, without changing any
work cell or moving the work head. -/
theorem compiled_graph_origin {N k : ℕ} (A : Fin N → Fin N → Bool) (s t : Fin N)
    (i : Fin (graphSize s t+2)) (j : ℕ) (tape : ℕ → Symbol) (hj : j≤k) :
    ∃ as : List (Fin 1), as.length≤4*(i.val+graphPrefix s t+3) ∧
      Within (compile (origin 3)) (graphInput A s t) (2*k+1)
        (encode (originStart (F:=3) i j tape)) as ∧
      read (unboundedStep (compile (origin 3)) (graphInput A s t))
        (encode (originStart (F:=3) i j tape)) as=
          encode (originResult (F:=3) (graphDataStart s t) j tape) := by
  let fields := graph_fields A s t (0 : Fin 3) 1 2
  obtain ⟨as,ha,he,hs⟩ := origin_first_exit fields i j tape hj
  refine ⟨expand as,?_,hs.expand,?_⟩
  · rw [Counter.expand_length]
    apply Nat.mul_le_mul_left
    change as.length≤ i.val+graphPrefix s t+3
    simpa only [graphFields,fieldLength,graphPrefix,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
      Nat.add_zero] using ha
  · rw [read_expand]
    exact congrArg encode he.before.replay

end P11.Complexity.WorkTape.TwoTrack.Wide
