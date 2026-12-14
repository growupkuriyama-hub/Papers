import P13.PhysicalFenceInstall

/-! Replay a binary allocator on the guest-data track before installing
a fence. A return is admitted only at an aligned compiled control;
intermediate reads, writes and half movements cannot return early. -/
namespace P11.Complexity.WorkTape.TwoTrack.SpaceFence
open P11.FixedTyping.LabelledGraph
open TwoTrack

def openConfig {q N : ℕ} : UnboundedState q N→Config q N
  | none => none
  | some none => some none
  | some (some (pc,i,j,t)) => some (some (pc,i,j,openTape t))

@[simp] theorem open_config_head {q N : ℕ} (p : UnboundedState q N) :
    head (openConfig p)=workHead p := by rcases p with _|(_|_) <;> rfl

@[simp] theorem open_config_start {q c N : ℕ} (M : Program q c) :
    openConfig (unboundedStart M : UnboundedState q N)=initial (guest M) := rfl

private theorem open_put (t : ℕ→Bool) (j : ℕ) (b : Bool) :
    put (openTape t) j (false,b)=openTape (writeNat t j b) := by
  funext p
  by_cases h : p=j <;> simp [put,openTape,writeNat,h]

@[simp] theorem open_guest_step {q c N : ℕ} (M : Program q c) (x : Fin N→Bool)
    (p : UnboundedState q N) (a : Fin c) :
    TwoTrack.step (guest M) x (openConfig p) a=openConfig (unboundedStep M x p a) := by
  rcases p with _|(_|⟨pc,i,j,t⟩)
  · rfl
  · rfl
  simp only [openConfig,TwoTrack.step,guest,unboundedStep,openTape]
  cases he : M.action pc (readInput x i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next k b di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;>
      simp [hi,hj,openConfig,open_put]

theorem open_guest_trace {q c N cap : ℕ} (M : Program q c) (x : Fin N→Bool)
    (p : UnboundedState q N) (as : List (Fin c)) (h : Within M x cap p as) :
    BoundedTrace (guest M) x cap (openConfig p) as := by
  induction h with
  | nil h => exact .nil (by rw [open_config_head]; exact (inside_iff_head ..).mp h)
  | cons h _ ih =>
    exact .cons (by rw [open_config_head]; exact (inside_iff_head ..).mp h) (by rwa [open_guest_step])

def alignedExit {q : ℕ} (exit : Fin q→Bool) (p : Fin (controlSize q)) : Bool :=
  match phaseCodec q p with
  | .inl v => exit v
  | .inr _ => false

@[simp] theorem aligned_exit_open {q N : ℕ} (exit : Fin q→Bool) (p : Config q N) :
    atExit (alignedExit exit) (openConfig (encode p))=atExit exit p := by
  rcases p with _|(_|⟨pc,i,j,t⟩) <;> simp [alignedExit,openConfig,encode,active,aligned,atExit]

private theorem after_reading_not_exit {q N : ℕ} (exit : Fin q→Bool) (p : Phase q)
    (i : Fin (N+2)) (j : ℕ) (t : ℕ→Bool) (h : ∃ rhs,p=.inr rhs) :
    atExit (alignedExit exit) (openConfig (active p i j t))=false := by
  obtain ⟨r,rfl⟩ := h
  simp [alignedExit,openConfig,active,atExit]

private theorem packet_inside_not_exit {q c N : ℕ} (A : Source q c) (f : Fin q→Bool)
    (x : Fin N→Bool) (p : Config q N) (a : Fin c) :
    let s := unboundedStep (compile A) x
    let p₀ := encode p
    atExit (alignedExit f) (openConfig (s p₀ a))=false ∧
    atExit (alignedExit f) (openConfig (s (s p₀ a) a))=false ∧
    atExit (alignedExit f) (openConfig (s (s (s p₀ a) a) a))=false := by
  rcases p with _|(_|⟨pc,i,j,t⟩)
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  let F := unboundedStep (compile A) x
  let r := active (reading pc (t j).1) i (2*j+1) (pack t)
  have h₁ : F (encode (some (some (pc,i,j,t)))) a=r := by
    change unboundedStep (compile A) x (active (aligned pc) i (2*j) (pack t)) a=r
    have hWrite : writeNat (pack t) (2*j) (t j).1=pack t := by
      rw [←pack_first,write_same_value]
    simp only [micro_step,codeAction,aligned,move,moveNat,pack_first,hWrite]
    rfl
  have hRead : atExit (alignedExit f) (openConfig r)=false :=
    after_reading_not_exit f _ _ _ _ ⟨_,rfl⟩
  dsimp only
  rw [show unboundedStep (compile A) x (encode (some (some (pc,i,j,t)))) a=r from h₁]
  refine ⟨hRead,?_⟩
  have hLeft : moveNat .left (2*j+1)=some (2*j) := by
    simp [moveNat,show 2*j+1≠0 by omega]
  have hMicro : F r a =
      match A.action pc (readInput x i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next k v di dj =>
        match move di i with
        | none => some none
        | some i' => active (writing k v.1 dj) i' (2*j) (writeNat (pack t) (2*j+1) v.2) := by
    change unboundedStep (compile A) x (active (reading pc (t j).1) i (2*j+1) (pack t)) a=_
    rw [micro_step]
    simp only [codeAction,reading,pack_second,Prod.eta,hLeft]
    cases he : A.action pc (readInput x i) (t j) a with
    | accept => rfl
    | reject => rfl
    | next k v di dj => cases hi : move di i <;> simp [hi,hLeft,active]
  rw [show unboundedStep (compile A) x r a=_ from hMicro]
  cases he : A.action pc (readInput x i) (t j) a with
  | accept => exact ⟨rfl,rfl⟩
  | reject => exact ⟨rfl,rfl⟩
  | next k v di dj =>
    cases hi : move di i with
    | none => simp only [hi]; exact ⟨rfl,rfl⟩
    | some i' =>
      simp only [hi]
      refine ⟨after_reading_not_exit f _ _ _ _ ⟨_,rfl⟩,?_⟩
      rw [micro_step]
      simp only [codeAction,writing,move]
      cases hMove : moveNat dj (2*j)
      · simp only [hMove]; rfl
      · simp only [hMove]
        exact after_reading_not_exit f _ _ _ _ ⟨_,rfl⟩

theorem open_compiled_first_exit {q c N k : ℕ} (M : Source q c) (x : Fin N→Bool)
    (f : Fin q→Bool) {p u : Config q N} {as : List (Fin c)}
    (h : FirstExit M x f p as u) (hB : BoundedTrace M x k p as) :
    FirstExit (guest (compile M)) x (alignedExit f) (openConfig (encode p))
      (TwoTrack.expand as) (openConfig (encode u)) ∧
    BoundedTrace (guest (compile M)) x (2*k+1) (openConfig (encode p)) (TwoTrack.expand as) := by
  refine ⟨?_,open_guest_trace _ x _ _ hB.expand⟩
  induction h with
  | done he => exact .done (by simpa only [aligned_exit_open] using he)
  | @more p a as u hf hn ih =>
    have hTail := ih (by cases hB with | cons _ h => exact h)
    let s := unboundedStep (compile M) x
    have hFour : s (s (s (s (encode p) a) a) a) a=encode (TwoTrack.step M x p a) :=
      four_steps M x p a a a a
    rw [←hFour] at hTail
    have hMicro := packet_inside_not_exit M f x p a
    change FirstExit (guest (compile M)) x (alignedExit f) (openConfig (encode p))
      (a::a::a::a::TwoTrack.expand as) (openConfig (encode u))
    refine .more (by simpa only [aligned_exit_open] using hf) ?_
    rw [open_guest_step]
    refine .more hMicro.1 ?_
    rw [open_guest_step]
    refine .more hMicro.2.1 ?_
    rw [open_guest_step]
    refine .more hMicro.2.2 ?_
    rw [open_guest_step]
    exact hTail

end P11.Complexity.WorkTape.TwoTrack.SpaceFence
