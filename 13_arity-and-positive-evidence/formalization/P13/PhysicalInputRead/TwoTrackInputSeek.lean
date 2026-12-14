import P13.PhysicalInputRead.TwoTrackCounterLink

/-! A read-only input access routine in the literal head-motion model.
It consumes a delimited scratch counter, by decrementing once per head
move. No indexed read is used by its source table. -/
namespace P11.Complexity.WorkTape.TwoTrack.Counter

open P11.FixedTyping.LabelledGraph

def symbolPC : InputSymbol → Fin 4
  | .leftEnd => 0
  | .bit false => 1
  | .bit true => 2
  | .rightEnd => 3

def seek : Source (5+4) 1 where
  initial := leftPC scanPC
  action pc x b a :=
    match finSumFinEquiv.symm pc with
    | .inl p =>
      if p=donePC true then .next (rightPC (symbolPC x)) b .stay .stay
      else if p=donePC false then .next (leftPC scanPC) b .right .right
      else mapOp leftPC ((program false).action p x b a)
    | .inr p => .next (rightPC p) b .stay .stay

private theorem seek_before {n : ℕ} (input : Fin n → Bool) (p : Config 5 n) (a : Fin 1)
    (h : atExit exit p=false) :
    step seek input (mapConfig leftPC p) a =
      mapConfig leftPC (step (program false) input p a) := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  change exit s=false at h
  simp only [exit,decide_eq_false_iff_not,not_or] at h
  simp only [mapConfig,step,seek,leftPC,Equiv.symm_apply_apply,h.1,h.2,ite_false]
  cases (program false).action s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next p b di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj,leftPC]

private theorem seek_ripple {n : ℕ} (input : Fin n → Bool)
    {p u : Config 5 n} {as : List (Fin 1)}
    (h : FirstExit (program false) input exit p as u) :
    read (step seek input) (mapConfig leftPC p) as=mapConfig leftPC u := by
  induction h with
  | done => rfl
  | more hh _ ih => rw [read_cons,seek_before input _ _ hh,ih]

private theorem seek_more {n : ℕ} (input : Fin n → Bool) (i i' : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (hi : move .right i=some i') :
    step seek input (mapConfig leftPC (live (donePC false) i b t)) 0 =
      mapConfig leftPC (live scanPC i' (b+1) t) := by
  have he : donePC false≠donePC true := by decide
  simp [step,mapConfig,live,seek,leftPC,he,hi,moveNat,put_same]

def observed {n : ℕ} (x : InputSymbol) (i : Fin (n+2)) (b : ℕ) (t : ℕ → Symbol) :
    Config (5+4) n := some (some (rightPC (symbolPC x),i,b,t))

private theorem seek_return {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) :
    step seek input (mapConfig leftPC (live (donePC true) i b t)) 0 =
      observed (readInput input i) i b t := by
  simp [step,mapConfig,live,seek,leftPC,observed,move,moveNat,put_same]

private theorem seek_source_aux {n : ℕ} (input : Fin n → Bool) (b : ℕ) (v : ℕ)
    (i goal : Fin (n+2)) (t : ℕ → Symbol) (w : List Bool)
    (hv : value w=v) (hg : i.val+v=goal.val)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol), as.length≤(v+1)*(2*w.length+3) ∧
      read (step seek input) (mapConfig leftPC (live scanPC i (b+1) t)) as =
        observed (readInput input goal) goal b u ∧
      (∀ k, k≤b ∨ b+w.length<k → u k=t k) := by
  induction v generalizing i t w with
  | zero =>
    have he : i=goal := Fin.ext (by simpa using hg)
    subst goal
    have hwrap := (decrement_wrap_iff w).mpr hv
    obtain ⟨as,u,ha,hs,_,hout⟩ := counter_first_exit false input i t b w hl hw hr
    rw [hwrap] at hs
    refine ⟨as++[0],u,?_,?_,hout⟩
    · simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
      omega
    · rw [read_append,seek_ripple input hs,read_cons,seek_return,read_nil]
  | succ v ih =>
    have hnow : value w≠0 := by omega
    have hwrap : (ripple false w).1=false := by
      cases h : (ripple false w).1
      · rfl
      · exact (hnow ((decrement_wrap_iff w).mp h)).elim
    have he : value (ripple false w).2 = v := by
      have := decrement_value w
      simp only [hwrap,Bool.false_eq_true,if_false,Nat.add_zero,hv] at this
      omega
    obtain ⟨as,u,ha,hs,hu,hout⟩ := counter_first_exit false input i t b w hl hw hr
    rw [hwrap] at hs
    have hib : i.val+1<n+2 := by have := goal.isLt; omega
    let i' : Fin (n+2) := ⟨i.val+1,hib⟩
    have hmove : move .right i=some i' := by simp [move,hib,i']
    have hleft : u b=marker := (hout _ (Or.inl le_rfl)).trans hl
    have hright : u (b+1+(ripple false w).2.length)=marker := by
      rw [length_ripple,hout _ (.inr (by omega)),hr]
    obtain ⟨cs,p,hc,htrace,hout'⟩ := ih i' u (ripple false w).2 he (by dsimp [i']; omega)
      hleft hu hright
    rw [length_ripple] at hc
    refine ⟨as++0::cs,p,?_,?_,?_⟩
    · have hc' : as.length+1 ≤ 2*w.length+3 := by omega
      simp only [List.length_append,List.length_cons]
      calc
        as.length+(cs.length+1) = (as.length+1)+cs.length := by omega
        _ ≤ (2*w.length+3)+(v+1)*(2*w.length+3) := Nat.add_le_add hc' hc
        _ = _ := by ring
    · rw [read_append,seek_ripple input hs,read_cons,seek_more input i i' b u hmove,htrace]
    · intro k hk
      rw [hout' k (by simpa only [length_ripple] using hk),hout k hk]

/-- The caller supplies a preformatted scratch register containing the
nonnegative offset. On an in-range address the actual binary program
reads the correct symbol (including either end marker), changes no
other register, and leaves the input head at the requested position. -/
theorem compiled_seek {n : ℕ} (input : Fin n → Bool) (b : ℕ)
    (i goal : Fin (n+2)) (t : ℕ → Symbol) (w : List Bool)
    (hg : i.val+value w=goal.val)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol), as.length≤4*((value w+1)*(2*w.length+3)) ∧
      read (unboundedStep (compile seek) input)
        (encode (mapConfig leftPC (live scanPC i (b+1) t))) as =
      encode (observed (readInput input goal) goal b u) ∧
      (∀ k, k≤b ∨ b+w.length<k → u k=t k) := by
  obtain ⟨as,u,ha,he,hout⟩ := seek_source_aux input b (value w) i goal t w rfl hg hl hw hr
  refine ⟨expand as,u,?_,?_,hout⟩
  · rw [expand_length]
    exact Nat.mul_le_mul_left _ ha
  · rw [read_expand,he]


private theorem seek_overrun {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (b : ℕ) (t : ℕ → Symbol) (hi : ¬ i.val+1<n+2) :
    step seek input (mapConfig leftPC (live (donePC false) i b t)) 0 = some none := by
  have he : donePC false≠donePC true := by decide
  simp [step,mapConfig,live,seek,leftPC,he,move,hi,moveNat]

private theorem seek_bad_aux {n : ℕ} (input : Fin n → Bool) (b v : ℕ)
    (i : Fin (n+2)) (t : ℕ → Symbol) (w : List Bool) (hv : value w=v) (hg : n+2 ≤ i.val+v)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    ∃ as : List (Fin 1), as.length≤(v+1)*(2*w.length+3) ∧
      read (step seek input) (mapConfig leftPC (live scanPC i (b+1) t)) as=some none := by
  induction v generalizing i t w with
  | zero => have := i.isLt; omega
  | succ v ih =>
    have hnow : value w≠0 := by omega
    have hwrap : (ripple false w).1=false := by
      cases h : (ripple false w).1
      · rfl
      · exact (hnow ((decrement_wrap_iff w).mp h)).elim
    have he : value (ripple false w).2 = v := by
      have := decrement_value w
      simp only [hwrap,Bool.false_eq_true,if_false,Nat.add_zero,hv] at this
      omega
    obtain ⟨as,u,ha,hs,hu,hout⟩ := counter_first_exit false input i t b w hl hw hr
    rw [hwrap] at hs
    by_cases hib : i.val+1<n+2
    · let i' : Fin (n+2) := ⟨i.val+1,hib⟩
      have hmove : move .right i=some i' := by simp [move,hib,i']
      have hleft : u b=marker := (hout _ (Or.inl le_rfl)).trans hl
      have hright : u (b+1+(ripple false w).2.length)=marker := by
        rw [length_ripple,hout _ (.inr (by omega)),hr]
      obtain ⟨cs,hc,htrace⟩ := ih i' u (ripple false w).2 he (by dsimp [i']; omega)
        hleft hu hright
      rw [length_ripple] at hc
      refine ⟨as++0::cs,?_,?_⟩
      · have hc' : as.length+1 ≤ 2*w.length+3 := by omega
        simp only [List.length_append,List.length_cons]
        calc
          as.length+(cs.length+1) = (as.length+1)+cs.length := by omega
          _ ≤ (2*w.length+3)+(v+1)*(2*w.length+3) := Nat.add_le_add hc' hc
          _ = _ := by ring
      · rw [read_append,seek_ripple input hs,read_cons,seek_more input i i' b u hmove,htrace]
    · refine ⟨as++[0],?_,?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
        have ht : 2*w.length+3 ≤ (v+1+1)*(2*w.length+3) := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*w.length+3) (by omega : 1≤v+1+1)
        omega
      · rw [read_append,seek_ripple input hs,read_cons,seek_overrun input i b u hib,read_nil]

/-- A walk off the right end rejects; it does not return an arbitrary
datum or confuse the last end marker with an out-of-range address. -/
theorem compiled_seek_out_of_range {n : ℕ} (input : Fin n → Bool) (b : ℕ)
    (i : Fin (n+2)) (t : ℕ → Symbol) (w : List Bool) (hg : n+2 ≤ i.val+value w)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    ∃ as : List (Fin 1), as.length≤4*((value w+1)*(2*w.length+3)) ∧
      read (unboundedStep (compile seek) input)
        (encode (mapConfig leftPC (live scanPC i (b+1) t))) as = some none := by
  obtain ⟨as,ha,he⟩ := seek_bad_aux input b (value w) i t w rfl hg hl hw hr
  refine ⟨expand as,?_,?_⟩
  · rw [expand_length]
    exact Nat.mul_le_mul_left _ ha
  · rw [read_expand,he]
    rfl


/-- Normalize the input head, preserving the virtual work tape and its
head. This makes a stored address absolute rather than relative. -/
def rewindInput : Source 2 1 where
  initial := 0
  action p x b _ :=
    if p=0 then
      match x with
      | .leftEnd => .next 1 b .stay .stay
      | _ => .next 0 b .left .stay
    else .next p b .stay .stay

def rewindExit (p : Fin 2) : Bool := decide (p=1)

def rewindConfig {n : ℕ} (p : Fin 2) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config 2 n := some (some (p,i,j,t))

private theorem rewind_right_symbol {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (i' : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (he : i.val≠0)
    (hi : move .left i=some i') :
    step rewindInput input (rewindConfig 0 i j t) 0=rewindConfig 0 i' j t := by
  by_cases hd : i.val≤n <;> simp [step,rewindConfig,rewindInput,readInput,he,hd,moveNat,hi,put_same]

theorem rewind_first_exit {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (j : ℕ) (t : ℕ → Symbol) :
    FirstExit rewindInput input rewindExit (rewindConfig 0 i j t) (List.replicate (i.val+1) 0)
      (rewindConfig 1 0 j t) := by
  generalize hv : i.val = v
  induction v generalizing i with
  | zero =>
    have hi : i=0 := Fin.ext hv
    subst i
    have hs : step rewindInput input (rewindConfig 0 (0 : Fin (n+2)) j t) 0=rewindConfig 1 0 j t := by
      simp [step,rewindInput,readInput,rewindConfig,move,moveNat,put_same]
    refine FirstExit.more rfl ?_
    rw [hs]
    exact .done rfl
  | succ v ih =>
    let i' : Fin (n+2) := ⟨v,by have := i.isLt; omega⟩
    have he : i.val≠0 := by omega
    have hm : move .left i=some i' := by
      simp only [move,if_neg he,Option.some.injEq]
      apply Fin.ext
      simp [i',hv]
    rw [List.replicate_succ]
    refine FirstExit.more rfl ?_
    rw [rewind_right_symbol input i i' j t he hm]
    exact ih i' rfl

def absoluteSeek : Source (2+(5+4)) 1 := link rewindInput seek rewindExit (fun _ => seek.initial)

theorem compiled_absolute_seek {n : ℕ} (input : Fin n → Bool) (b : ℕ)
    (i goal : Fin (n+2)) (t : ℕ → Symbol) (w : List Bool)
    (hg : value w=goal.val) (hl : t b=marker) (hw : Bits t (b+1) w)
    (hr : t (b+1+w.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol),
      as.length≤4*(i.val+2+(value w+1)*(2*w.length+3)) ∧
      read (unboundedStep (compile absoluteSeek) input)
        (encode (mapConfig leftPC (rewindConfig 0 i (b+1) t))) as =
      encode (mapConfig rightPC (observed (readInput input goal) goal b u)) ∧
      (∀ k, k≤b ∨ b+w.length<k → u k=t k) := by
  obtain ⟨w',u,hf,hread,hout⟩ := seek_source_aux input b (value w) 0 goal t w rfl
    (by simpa using hg) hl hw hr
  have hp := rewind_first_exit input i (b+1) t
  refine ⟨expand (List.replicate (i.val+1) 0++0::w'),u,?_,?_,hout⟩
  · rw [expand_length,List.length_append,List.length_replicate,List.length_cons]
    apply Nat.mul_le_mul_left
    omega
  · unfold absoluteSeek
    rw [linked_binary_replay rewindInput seek rewindExit (fun _ => seek.initial) input hp 0 w']
    change encode (mapConfig rightPC (read (step seek input)
        (mapConfig leftPC (live scanPC 0 (b+1) t)) w')) = _
    rw [hread]

end P11.Complexity.WorkTape.TwoTrack.Counter
