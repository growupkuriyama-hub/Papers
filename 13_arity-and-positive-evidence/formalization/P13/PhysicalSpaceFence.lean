import P13.PhysicalInputRead.TwoTrackSpace
import P13.PhysicalCounting.TwoTrackCommandLoop

/-! Physical enforcement of a work-head bound. One track is an
immutable fence bit and the other is the guest binary tape. A right
move at the fence rejects before either head moves. The source need
not honor any workspace discipline itself. -/
namespace P11.Complexity.WorkTape.TwoTrack.SpaceFence
open P11.FixedTyping.LabelledGraph
open TwoTrack

def guest {q c : ℕ} (M : Program q c) : Source q c where
  initial := M.initial
  action p i v a :=
    match M.action p i v.2 a with
    | .accept => .accept
    | .reject => .reject
    | .next q b di dj =>
      if v.1=true ∧ dj=.right then .reject else .next q (v.1,b) di dj

def fenceTape (k : ℕ) (t : ℕ→Bool) (p : ℕ) : Symbol := (decide (p=k),t p)

def fenceConfig {q N : ℕ} (k : ℕ) : UnboundedState q N→Config q N
  | none => none
  | some none => some none
  | some (some (pc,i,j,t)) => some (some (pc,i,j,fenceTape k t))

@[simp] theorem fence_config_head {q N : ℕ} (k : ℕ) (p : UnboundedState q N) :
    head (fenceConfig k p)=workHead p := by
  rcases p with _|(_|⟨pc,i,j,t⟩) <;> rfl

@[simp] theorem fence_config_accept {q N : ℕ} (k : ℕ) (p : UnboundedState q N) :
    fenceConfig k p=none ↔ p=none := by
  rcases p with _|(_|⟨pc,i,j,t⟩) <;> simp [fenceConfig]

private theorem fence_write (k j : ℕ) (t : ℕ→Bool) (b : Bool) :
    put (fenceTape k t) j ((fenceTape k t j).1,b)=fenceTape k (writeNat t j b) := by
  funext p
  by_cases h : p=j
  · subst p; simp [put,fenceTape,writeNat]
  · simp [put,fenceTape,writeNat,h]

@[simp] theorem fence_step {q c N : ℕ} (M : Program q c) (x : Fin N→Bool) (k : ℕ)
    (p : UnboundedState q N) (a : Fin c) (hp : workHead p≤k) :
    TwoTrack.step (guest M) x (fenceConfig k p) a =
      if workHead (unboundedStep M x p a)≤k then fenceConfig k (unboundedStep M x p a) else some none := by
  rcases p with _|(_|⟨pc,i,j,t⟩)
  · simp [fenceConfig,TwoTrack.step,unboundedStep,workHead]
  · simp [fenceConfig,TwoTrack.step,unboundedStep,workHead]
  change j≤k at hp
  simp only [fenceConfig,TwoTrack.step,guest,unboundedStep,fenceTape]
  cases op : M.action pc (readInput x i) (t j) a with
  | accept => simp [fenceConfig,workHead]
  | reject => simp [fenceConfig,workHead]
  | next st b di dj =>
    have hPut : put (fenceTape k t) j (decide (j=k),b)=fenceTape k (writeNat t j b) := fence_write k j t b
    cases hi : move di i with
    | none =>
      by_cases hBad : j=k ∧ dj=.right <;> simp [hBad,hi,fenceConfig,workHead]
    | some i' =>
      cases dj with
      | stay =>
        simp [hi,moveNat,fenceConfig,workHead,hp,hPut]
      | left =>
        by_cases hj : j=0
        · simp [hi,moveNat,fenceConfig,workHead,hj]
        · simp [hi,moveNat,fenceConfig,workHead,hj,
            (Nat.sub_le j 1).trans hp,hPut]
      | right =>
        by_cases hj : j=k
        · subst k; simp [hi,moveNat,fenceConfig,workHead]
        · have hn : j+1≤k := by omega
          simp [hj] at hPut
          simp [hi,moveNat,fenceConfig,workHead,hj,hn,hPut]

/-- Every unbounded guest attempt, not just a successful one, stays
within the already installed fence. -/
theorem fenced_all_traces {q c N : ℕ} (M : Program q c) (x : Fin N→Bool) (k : ℕ)
    (p : UnboundedState q N) (hp : workHead p≤k) (as : List (Fin c)) :
    BoundedTrace (guest M) x k (fenceConfig k p) as := by
  induction as generalizing p with
  | nil => exact .nil (by simpa using hp)
  | cons a as ih =>
    refine .cons (by simpa using hp) ?_
    rw [fence_step M x k p a hp]
    by_cases hs : workHead (unboundedStep M x p a)≤k
    · rw [if_pos hs]; exact ih _ hs
    · rw [if_neg hs]; exact ih (some none) (Nat.zero_le _)

theorem fenced_trace_accepts_iff {q c N : ℕ} (M : Program q c) (x : Fin N→Bool) (k : ℕ)
    (p : UnboundedState q N) (hp : workHead p≤k) (as : List (Fin c)) :
    read (TwoTrack.step (guest M) x) (fenceConfig k p) as=none ↔
      Within M x k p as ∧ read (unboundedStep M x) p as=none := by
  have hReject (as : List (Fin c)) : read (TwoTrack.step (guest M) x) (some none) as=some none := by
    induction as with
    | nil => rfl
    | cons a as ih => exact ih
  induction as generalizing p with
  | nil =>
    simp only [read_nil,fence_config_accept]
    exact ⟨fun h => ⟨.nil ((inside_iff_head ..).mpr hp),h⟩,And.right⟩
  | cons a as ih =>
    simp only [read_cons]
    rw [fence_step M x k p a hp]
    by_cases hs : workHead (unboundedStep M x p a)≤k
    · rw [if_pos hs]
      refine (ih _ hs).trans ⟨fun ⟨h,h'⟩ => ⟨.cons ((inside_iff_head ..).mpr hp) h,h'⟩,
        fun ⟨h,h'⟩ => by cases h with | cons _ h => exact ⟨h,h'⟩⟩
    · rw [if_neg hs,hReject]
      constructor
      · intro h; cases h
      · rintro ⟨h,_⟩
        cases h with
        | cons _ h =>
          have hs' : inside k (unboundedStep M x p a) := by cases h <;> assumption
          exact (hs ((inside_iff_head ..).mp hs')).elim

theorem fenced_guest_exact {q c N : ℕ} (M : Program q c) (x : Fin N→Bool) (k : ℕ)
    (p : UnboundedState q N) (hp : workHead p≤k) :
    Reach (unboundedStep (compile (guest M)) x) (encode (fenceConfig k p)) none ↔
      ∃ as, Within M x k p as ∧ read (unboundedStep M x) p as=none := by
  refine (binary_reach_accept (guest M) x (fenceConfig k p)).trans ?_
  constructor
  · rintro ⟨as,ha⟩
    exact ⟨as,(fenced_trace_accepts_iff M x k p hp as).mp ha⟩
  · rintro ⟨as,hs,ha⟩
    exact ⟨as,(fenced_trace_accepts_iff M x k p hp as).mpr ⟨hs,ha⟩⟩

/-- A bound on all virtual traces gives a bound on arbitrary physical
prefixes. Unlike expanded test words these can stop off alignment or
use different choices at every microstep. -/
theorem compile_all_prefixes {q c N k : ℕ} (M : Source q c) (x : Fin N→Bool)
    (p : Config q N) (h : ∀ as, head (read (TwoTrack.step M x) p as)≤k) (as : List (Fin c)) :
    Within (compile M) x (2*k+1) (encode p) as := by
  let step := unboundedStep (compile M) x
  have h₀ : workHead (encode p)≤2*k := by
    have h0 := h []
    rw [head_encode]
    exact Nat.mul_le_mul_left _ h0
  have h₁ (a : Fin c) : workHead (step (encode p) a)≤2*k+1 :=
    (workHead_step_le (compile M) x (encode p) a).trans (by omega)
  have h₂ (a b : Fin c) : workHead (step (step (encode p) a) b)≤2*k :=
    (head_after_two M x p a b).trans (by rwa [head_encode] at h₀)
  have h₃ (a b c : Fin _) : workHead (step (step (step (encode p) a) b) c)≤2*k+1 :=
    (workHead_step_le (compile M) x _ c).trans (by have := h₂ a b; omega)
  have b0 := (inside_iff_head (2*k+1) (encode p)).mpr (h₀.trans (Nat.le_succ _))
  have b1 (a : Fin c) := (inside_iff_head (2*k+1) (step (encode p) a)).mpr (h₁ a)
  have b2 (a b : Fin c) := (inside_iff_head (2*k+1) (step (step (encode p) a) b)).mpr ((h₂ a b).trans (Nat.le_succ _))
  have b3 (a b c : Fin _) := (inside_iff_head (2*k+1) (step (step (step (encode p) a) b) c)).mpr (h₃ a b c)
  match as with
  | [] => exact .nil b0
  | [a] => exact .cons b0 (.nil (b1 a))
  | [a,b] => exact .cons b0 (.cons (b1 a) (.nil (b2 a b)))
  | [a,b,c] => exact .cons b0 (.cons (b1 a) (.cons (b2 a b) (.nil (b3 a b c))))
  | a::b::c::d::as =>
    have h' (w : List (Fin _)) := h (b::w)
    have hTail := compile_all_prefixes M x (TwoTrack.step M x p b) h' as
    have he := four_steps M x p a b c d
    change step (step (step (step (encode p) a) b) c) d=encode (TwoTrack.step M x p b) at he
    have ht : Within (compile M) x (2*k+1) (step (step (step (step (encode p) a) b) c) d) as := by
      rw [he]
      exact hTail
    exact .cons b0 (.cons (b1 a) (.cons (b2 a b) (.cons (b3 a b c) ht)))
termination_by as.length

theorem fenced_binary_all_prefixes {q c N : ℕ} (M : Program q c) (x : Fin N→Bool) (k : ℕ)
    (p : UnboundedState q N) (hp : workHead p≤k) (as : List (Fin c)) :
    Within (compile (guest M)) x (2*k+1) (encode (fenceConfig k p)) as := by
  apply compile_all_prefixes
  intro w
  exact TwoTrack.CommandLoop.last_head (fenced_all_traces M x k p hp w)

end P11.Complexity.WorkTape.TwoTrack.SpaceFence
