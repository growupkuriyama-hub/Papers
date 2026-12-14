import P13.PhysicalInputRead.TwoTrackLink
import P13.PhysicalInputRead.TwoTrackCounterSweep

/-! Counter completion states can be replaced by real handoffs. The
verified call preserves the numerical result, input head, work head,
and neighboring registers before the caller takes over. -/
namespace P11.Complexity.WorkTape.TwoTrack.Counter

open P11.FixedTyping.LabelledGraph

def exit (p : Fin 5) : Bool := decide (p=donePC false ∨ p=donePC true)

@[simp] theorem exit_done (b : Bool) : exit (donePC b)=true := by cases b <;> simp [exit]

theorem counter_done_stable (carry : Bool) {n : ℕ} (input : Fin n → Bool)
    (p : Config 5 n) (a : Fin 1) (hp : atExit exit p=true) :
    step (program carry) input p a=p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · simp [atExit] at hp
  · simp [atExit] at hp
  change exit s = true at hp
  simp only [exit,decide_eq_true_eq] at hp
  rcases hp with rfl | rfl <;>
    simp [step,program,action,donePC,scanPC,returnPC,move,moveNat]

theorem counter_first_exit (carry : Bool) {n : ℕ} (input : Fin n → Bool) (i : Fin (n+2))
    (t : ℕ → Symbol) (b : ℕ) (w : List Bool)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker) :
    ∃ (as : List (Fin 1)) (u : ℕ → Symbol), as.length≤2*w.length+2 ∧
      FirstExit (program carry) input exit (live scanPC i (b+1) t) as
        (live (donePC (ripple carry w).1) i b u) ∧
      Bits u (b+1) (ripple carry w).2 ∧ (∀ k, k≤b ∨ b+w.length<k → u k=t k) := by
  obtain ⟨f,u,hf,he,hu,hout⟩ := source_counter carry input i t b w hl hw hr
  have hex : atExit exit (read (step (program carry) input) (live scanPC i (b+1) t)
      (List.replicate f 0))=true := by rw [he]; exact exit_done _
  obtain ⟨as,ha,hs⟩ := first_exit_of_completed (program carry) input exit
    (counter_done_stable carry input) _ _ hex
  refine ⟨as,u,ha.trans (by simpa using hf),?_,hu,hout⟩
  rw [he] at hs
  exact hs

theorem linked_counter (carry : Bool) {r n : ℕ} (caller : Source r 1) (resume : Fin 5 → Fin r)
    (input : Fin n → Bool) (i : Fin (n+2)) (t : ℕ → Symbol) (b : ℕ) (w : List Bool)
    (hl : t b=marker) (hw : Bits t (b+1) w) (hr : t (b+1+w.length)=marker)
    (v : List (Fin 1)) :
    ∃ (choices : List (Fin 1)) (u : ℕ → Symbol), choices.length≤8*w.length+12+4*v.length ∧
      read (unboundedStep (compile (link (program carry) caller exit resume)) input)
        (encode (mapConfig leftPC (live scanPC i (b+1) t))) choices =
      encode (mapConfig rightPC (read (step caller input)
        (some (some (resume (donePC (ripple carry w).1),i,b,u))) v)) ∧
      Bits u (b+1) (ripple carry w).2 ∧ (∀ k, k≤b ∨ b+w.length<k → u k=t k) := by
  obtain ⟨as,u,hk,hs,hu,hout⟩ := counter_first_exit carry input i t b w hl hw hr
  refine ⟨expand (as++0::v),u,?_,?_,hu,hout⟩
  · rw [expand_length,List.length_append,List.length_cons]
    omega
  · exact linked_binary_replay (program carry) caller exit resume input hs 0 v


private def isAccept {q : ℕ} : Op q → Bool
  | .accept => true
  | _ => false

private theorem counter_never_accepts_op :
    ∀ (carry : Bool) (pc : Fin 5) (s : Symbol), isAccept (action carry pc s)=false := by decide

private theorem counter_never_accepts_step (carry : Bool) {n : ℕ} (input : Fin n → Bool)
    (p : Config 5 n) (a : Fin 1) (hp : p≠none) :
    step (program carry) input p a≠none := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · exact (hp rfl).elim
  · simp [step]
  simp only [step,program]
  cases hc : action carry s (t j) with
  | accept => have hh := counter_never_accepts_op carry s (t j); simp [hc,isAccept] at hh
  | reject => simp
  | next p b di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]

private theorem counter_never_accepts_read (carry : Bool) {n : ℕ} (input : Fin n → Bool)
    (p : Config 5 n) (w : List (Fin 1)) (hp : p≠none) :
    read (step (program carry) input) p w≠none := by
  induction w generalizing p with
  | nil => exact hp
  | cons a w ih => exact ih _ (counter_never_accepts_step carry input p a hp)

/-- Because the counter is deterministic and cannot accept on its own,
every accepting physical execution of a linked program must use the
unique certified macro result as the caller's initial configuration. -/
theorem linked_counter_accepts_iff (carry : Bool) {r n : ℕ}
    (caller : Source r 1) (resume : Fin 5 → Fin r) (input : Fin n → Bool)
    {p u : Config 5 n} {w : List (Fin 1)}
    (hp : p≠none) (hex : FirstExit (program carry) input exit p w u) :
    Reach (unboundedStep (compile (link (program carry) caller exit resume)) input)
      (encode (mapConfig leftPC p)) none ↔
      Reach (step caller input) (resumeConfig resume u) none := by
  rw [link_accepts_cases]
  constructor
  · rintro (⟨w,h⟩ | ⟨u',w',_,v,he,hv⟩)
    · exact (counter_never_accepts_read carry input p w hp h.replay).elim
    · have heq := he.unique_end hex
      subst u'
      exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact Or.inr ⟨u,w,0,v,hex,hv⟩

end P11.Complexity.WorkTape.TwoTrack.Counter
