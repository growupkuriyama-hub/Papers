import P11.TwoTrackInputLength
import P11.TwoTrackBoundedLink

/-! An arbitrary nondeterministic caller can follow deterministic
length initialization. Choices consumed during initialization are
irrelevant. Acceptance and the all-prefix space condition are exact
after the verified first-exit handoff. -/
namespace P11.Complexity.WorkTape.TwoTrack.Length

open P11.FixedTyping.LabelledGraph
open Counter (marker value)

def done (s : Fin 7) : Bool := decide (s=6)

def promote (c : ℕ) : Source 7 c where
  initial := 0
  action s x b _ := action s x b

@[simp] theorem promote_step {c n : ℕ} (input : Fin n → Bool) (p : Config 7 n) (a : Fin c) :
    step (promote c) input p a=step program input p 0 := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩) <;> rfl

def withLength {q c : ℕ} (m : Source q c) : Source (7+q) c :=
  link (promote c) m done (fun _ => m.initial)

private theorem promote_stable {c n : ℕ} (input : Fin n → Bool) (p : Config 7 n) (a : Fin c)
    (h : atExit done p=true) : step (promote c) input p a=p := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · cases h
  · cases h
  change decide (s=6)=true at h
  have h₀ := of_decide_eq_true h
  subst s
  change step (promote c) input (live 6 i j t) a=_
  rw [promote_step]
  change live 6 i j (put t j (t j)) = _
  simp only [Counter.put_same,live]

private def acceptsOp : Op 7 → Bool
  | .accept => true
  | _ => false

private theorem no_accept_op (s : Fin 7) (x : InputSymbol) (b : Symbol) :
    acceptsOp (action s x b)=false := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> cases x with
  | leftEnd => revert s; decide
  | rightEnd => revert s; decide
  | bit z => cases z <;> (revert s; decide)

private theorem no_accept_step {c n : ℕ} (input : Fin n → Bool) (p : Config 7 n)
    (a : Fin c) (h : p≠none) : step (promote c) input p a≠none := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · exact (h rfl).elim
  · simp [step]
  rw [promote_step]
  have hx := no_accept_op s (readInput input i) (t j)
  simp only [step,program]
  cases ha : action s (readInput input i) (t j) with
  | accept => simp [ha,acceptsOp] at hx
  | reject => simp
  | next u b di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]

private theorem no_accept_read {c n : ℕ} (input : Fin n → Bool) (p : Config 7 n)
    (w : List (Fin c)) (h : p≠none) : read (step (promote c) input) p w≠none := by
  induction w generalizing p with
  | nil => exact h
  | cons a w ih => exact ih _ (no_accept_step input p a h)

private theorem unique_end {c n : ℕ} {input : Fin n → Bool} {p u v : Config 7 n}
    {a b : List (Fin c)} (ha : FirstExit (promote c) input done p a u)
    (hb : FirstExit (promote c) input done p b v) : u=v := by
  induction ha generalizing b v with
  | done he =>
    cases hb with
    | done => rfl
    | more hf _ => rw [he] at hf; contradiction
  | @more p a w u he ht ih =>
    cases hb with
    | done hf => rw [he] at hf; contradiction
    | @more _ a' w' _ _ ht' =>
      have hs : step (promote c) input p a'=step (promote c) input p a := by simp
      rw [hs] at ht'
      exact ih ht'

private theorem pad_choices {c n k fuel : ℕ} {input : Fin n → Bool} {p u : Config 7 n}
    (a : Fin c) (h : Replay input k fuel p u) :
    BoundedTrace (promote c) input k p (List.replicate fuel a) ∧
      read (step (promote c) input) p (List.replicate fuel a)=u := by
  induction fuel generalizing p with
  | zero =>
    exact ⟨.nil h.space.initial_head_le,h.exec⟩
  | succ f ih =>
    have hs := h.space
    rw [List.replicate_succ] at hs
    cases hs with
    | cons hp hs =>
      have h₂ := h.exec
      rw [List.replicate_succ,read_cons] at h₂
      obtain ⟨ht,he⟩ := ih (p:=step program input p 0) ⟨h₂,hs⟩
      rw [List.replicate_succ,read_cons,promote_step]
      refine ⟨.cons hp ?_,he⟩
      rwa [promote_step]

private theorem first_exit_bounded {c n k : ℕ} (input : Fin n → Bool)
    (p : Config 7 n) (w : List (Fin c))
    (hw : atExit done (read (step (promote c) input) p w)=true)
    (hs : BoundedTrace (promote c) input k p w) :
    ∃ v, v.length≤w.length ∧ FirstExit (promote c) input done p v
      (read (step (promote c) input) p w) ∧ BoundedTrace (promote c) input k p v := by
  induction w generalizing p with
  | nil => exact ⟨[],le_rfl,.done hw,hs⟩
  | cons a w ih =>
    cases hs with
    | cons hp hu =>
      cases he : atExit done p with
      | true =>
        have stable (v : List (Fin c)) : read (step (promote c) input) p v=p := by
          induction v with
          | nil => rfl
          | cons a v ih => rw [read_cons,promote_stable input p a he,ih]
        rw [stable]
        exact ⟨[],Nat.zero_le _, .done he,.nil hp⟩
      | false =>
        rw [read_cons] at hw ⊢
        obtain ⟨v,hv,hr,ht⟩ := ih _ hw hu
        exact ⟨a::v,Nat.succ_le_succ hv,.more he hr,.cons hp ht⟩

/-- The initializer carries no accept instruction, even under
arbitrary (possibly malformed) tape contents. -/
theorem promote_no_accept {c : ℕ} (s : Fin 7) (x : InputSymbol) (b : Symbol) (a : Fin c) :
    (promote c).action s x b a≠.accept := by
  intro h
  have hh := no_accept_op s x b
  change action s x b=.accept at h
  rw [h] at hh
  cases hh

/-- Source-level characterization of the first completed length
frame, for lifting through other fixed tape representations. -/
theorem promote_first_exit {c n : ℕ} (input : Fin n → Bool) (a : Fin c) :
    ∃ (z : List (Fin c)) (u : ℕ → Symbol) (w : List Bool),
      z.length≤n*(2*width n+4)+3 ∧
      FirstExit (promote c) input done (initial (promote c))
        (z) (live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 u) ∧
      BoundedTrace (promote c) input (width n+1) (initial (promote c)) z ∧
      u 0=marker ∧ EndFrame u 1 w ∧ value w=n ∧ w.length=width n := by
  obtain ⟨f,u,w,hf,hr,hl,hframe,hv,hcan,_⟩ :=
    source_input_length input (width n) (fits_width n)
  obtain ⟨hs,he⟩ := pad_choices a hr
  let p : Config 7 n := initial (promote c)
  let t := live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 u
  change read (step (promote c) input) p (List.replicate f a)=t at he
  have he' : atExit done (read (step (promote c) input) p (List.replicate f a))=true := by
    rw [he]
    rfl
  obtain ⟨z,hz,ht,hb⟩ := first_exit_bounded input p _ he' hs
  rw [he] at ht
  rw [List.length_replicate] at hz
  have hw := canonical_exact_width hcan
  rw [hv] at hw
  exact ⟨z,u,w,hz.trans hf,ht,hb,hl,hframe,hv,hw⟩

/-- The bounded physical acceptor is exactly the caller run from the
register containing the actual input length. The initializer itself
cannot accept, and arbitrary choice sequences cannot change its
output. The hypothesis supplies space for the initializer as well
as the caller. -/
theorem with_length_accepts_iff {q c n k : ℕ} (m : Source q c) (a : Fin c)
    (input : Fin n → Bool) (hk : width n+1≤k) :
    ∃ (t : ℕ → Symbol) (w : List Bool),
      t 0=marker ∧ EndFrame t 1 w ∧ value w=n ∧ w.length=width n ∧
      (Accepts (compile (withLength m)) input (2*k+1) ↔
        ∃ v, BoundedTrace m input k
           (some (some (m.initial,(⟨n+1,by omega⟩ : Fin (n+2)),0,t))) v ∧
        read (step m input) (some (some (m.initial,(⟨n+1,by omega⟩ : Fin (n+2)),0,t))) v=none) := by
  obtain ⟨f,t,w,_,hr,hl,hframe,hv,hcan,_⟩ :=
    source_input_length input (width n) (fits_width n)
  have hw := canonical_exact_width hcan
  rw [hv] at hw
  obtain ⟨hs,he⟩ := pad_choices a hr
  let p : Config 7 n := initial (promote c)
  let u := live 6 (⟨n+1,by omega⟩ : Fin (n+2)) 0 t
  change read (step (promote c) input) p (List.replicate f a)=u at he
  have hdone : atExit done u=true := rfl
  have he' : atExit done (read (step (promote c) input) p (List.replicate f a))=true := by rw [he,hdone]
  obtain ⟨z,_,hz,ht⟩ := first_exit_bounded input p _ he' hs
  rw [he] at hz
  refine ⟨t,w,hl,hframe,hv,hw,?_⟩
  rw [withLength,link_bounded_accepts_cases]
  constructor
  · rintro (⟨xs,hxs,_⟩ | ⟨u',xs,_,ys,hxs,_,hys,hy⟩)
    · exact (no_accept_read input p xs (by simp [p,initial]) hxs.replay).elim
    · rw [unique_end hxs hz] at hys hy
      exact ⟨ys,hys,hy⟩
  · rintro ⟨ys,hys,hy⟩
    exact Or.inr ⟨u,z,a,ys,hz,ht.mono hk,hys,hy⟩

end P11.Complexity.WorkTape.TwoTrack.Length
