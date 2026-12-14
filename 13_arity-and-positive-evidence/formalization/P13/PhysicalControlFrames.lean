import P13.PhysicalFirstExitLink

/-! Preserve a bounded finite-control flag across a physical
subroutine without putting it on the tape. This realizes the
finite product of a caller flag and callee program counter. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.FixedTyping.LabelledGraph
open P11.Complexity.WorkTape
open TwoTrack

def framePC {P q : ℕ} (flag : Fin P) (pc : Fin q) : Fin (P*q) := finProdFinEquiv (flag,pc)

def frameSource {P q c : ℕ} (F : Fin P→Source q c) (initialFlag : Fin P) : Source (P*q) c where
  initial := framePC initialFlag (F initialFlag).initial
  action p x b a :=
    let (flag,pc) := finProdFinEquiv.symm p
    mapOp (framePC flag) ((F flag).action pc x b a)

def frameExit {P q : ℕ} (exit : Fin P→Fin q→Bool) (p : Fin (P*q)) : Bool :=
  let (flag,pc) := finProdFinEquiv.symm p
  exit flag pc

theorem frameExit_exact {P q n : ℕ} (exit : Fin P→Fin q→Bool) (flag : Fin P) (p : Config q n) :
    atExit (frameExit exit) (mapConfig (framePC flag) p)=atExit (exit flag) p := by
  rcases p with _|(_|⟨p,i,j,t⟩) <;> simp [atExit,frameExit,framePC,mapConfig]

theorem frameStep {P q c n : ℕ} (F : Fin P→Source q c) (init flag : Fin P) (x : Fin n→Bool)
    (s : Config q n) (a : Fin c) :
    TwoTrack.step (frameSource F init) x (mapConfig (framePC flag) s) a =
      mapConfig (framePC flag) (TwoTrack.step (F flag) x s a) := by
  rcases s with _|(_|⟨p,i,j,t⟩)
  · rfl
  · rfl
  have hA : (frameSource F init).action (framePC flag p) (readInput x i) (t j) a =
      mapOp (framePC flag) ((F flag).action p (readInput x i) (t j) a) := by
    change (let (g,k) := (finProdFinEquiv (m:=P) (n:=q)).symm (finProdFinEquiv (flag,p))
      mapOp (framePC g) ((F g).action k (readInput x i) (t j) a))=_
    rw [Equiv.symm_apply_apply]
  simp only [TwoTrack.step,mapConfig,hA]
  cases he : (F flag).action p (readInput x i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next k d di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj]

private theorem frame_head {P q n : ℕ} (f : Fin P) (p : Config q n) :
    head (mapConfig (framePC f) p)=head p := by
  rcases p with _|(_|⟨p,i,j,t⟩) <;> rfl

theorem frameBounded {P q c n k : ℕ} (F : Fin P→Source q c) (init flag : Fin P) (x : Fin n→Bool)
    {p : Config q n} {as : List (Fin c)} (H : BoundedTrace (F flag) x k p as) :
    BoundedTrace (frameSource F init) x k (mapConfig (framePC flag) p) as := by
  induction H with
  | nil h => exact .nil (by rwa [frame_head])
  | @cons p a ws h _ ih =>
    apply BoundedTrace.cons (by rwa [frame_head])
    rwa [frameStep]

theorem frameFirstExit {P q c n : ℕ} (F : Fin P→Source q c) (init flag : Fin P) (x : Fin n→Bool)
    (g : Fin P→Fin q→Bool) {p u : Config q n} {as : List (Fin c)}
    (H : FirstExit (F flag) x (g flag) p as u) :
    FirstExit (frameSource F init) x (frameExit g) (mapConfig (framePC flag) p) as (mapConfig (framePC flag) u) := by
  induction H with
  | done he => exact .done (by rwa [frameExit_exact])
  | @more p a w u hf _ ih =>
    apply FirstExit.more (by rwa [frameExit_exact])
    rwa [frameStep]

theorem frameRead {P q c n : ℕ} (F : Fin P→Source q c) (init flag : Fin P) (x : Fin n→Bool)
    (p : Config q n) (as : List (Fin c)) :
    read (TwoTrack.step (frameSource F init) x) (mapConfig (framePC flag) p) as =
      mapConfig (framePC flag) (read (TwoTrack.step (F flag) x) p as) := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => rw [read_cons,frameStep,ih,read_cons]

theorem compiledFrame {P q c n k : ℕ} (F : Fin P→Source q c) (init flag : Fin P) (x : Fin n→Bool)
    (p : Config q n) (as : List (Fin c)) (H : BoundedTrace (F flag) x k p as) :
    Within (compile (frameSource F init)) x (2*k+1) (encode (mapConfig (framePC flag) p)) (expand as) ∧
      read (unboundedStep (compile (frameSource F init)) x) (encode (mapConfig (framePC flag) p)) (expand as) =
        encode (mapConfig (framePC flag) (read (TwoTrack.step (F flag) x) p as)) := by
  refine ⟨(frameBounded F init flag x H).expand,?_⟩
  rw [read_expand,frameRead]

end P13.Diagnostics.Indexed.PhysicalAdapter
