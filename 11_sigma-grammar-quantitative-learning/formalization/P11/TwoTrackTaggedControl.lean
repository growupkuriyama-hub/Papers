import P11.TwoTrackFirstExitLink

/-! Preserve a finite observation across an independent command.
The tag is part of the finite control, not another work register. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

def tagPC {h q : ℕ} (f : Fin h) (p : Fin q) : Fin (h*q) := finProdFinEquiv (f,p)

def tagged {h q c : ℕ} (f : Fin h) (M : Source q c) : Source (h*q) c where
  initial := tagPC f M.initial
  action pc x b a :=
    let p := (finProdFinEquiv (m:=h) (n:=q)).symm pc
    mapOp (tagPC p.1) (M.action p.2 x b a)

def tagExit {h q : ℕ} (stop : Fin q → Bool) (pc : Fin (h*q)) : Bool :=
  stop ((finProdFinEquiv (m:=h) (n:=q)).symm pc).2

@[simp] theorem tagExit_config {h q n : ℕ} (f : Fin h) (stop : Fin q → Bool)
    (p : Config q n) : atExit (tagExit (h:=h) stop) (mapConfig (tagPC f) p)=atExit stop p := by
  rcases p with _ | (_ | ⟨p,i,j,t⟩) <;> simp [atExit,tagExit,tagPC,mapConfig]

theorem tagged_step {h q c n : ℕ} (f g : Fin h) (M : Source q c)
    (inp : Fin n → Bool) (p : Config q n) (a : Fin c) :
    step (tagged g M) inp (mapConfig (tagPC f) p) a=mapConfig (tagPC f) (step M inp p a) := by
  rcases p with _ | (_ | ⟨pc,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,mapConfig,tagged,tagPC,Equiv.symm_apply_apply]
  cases M.action pc (readInput inp i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next p b di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj,mapOp,tagPC]

theorem FirstExit.tag {h q c n k : ℕ} (f g : Fin h) {M : Source q c}
    {inp : Fin n → Bool} {stop : Fin q → Bool} {p u : Config q n} {as : List (Fin c)}
    (hf : FirstExit M inp stop p as u) (hs : BoundedTrace M inp k p as) :
    FirstExit (tagged g M) inp (tagExit stop) (mapConfig (tagPC f) p) as
      (mapConfig (tagPC f) u) ∧ BoundedTrace (tagged g M) inp k (mapConfig (tagPC f) p) as := by
  induction hf with
  | done h => exact ⟨.done (by simpa using h),.nil (by simpa using hs.initial_head_le)⟩
  | @more p a w u h _ ih =>
    cases hs with
    | cons hp hh =>
      obtain ⟨ha,hb⟩ := ih hh
      refine ⟨.more (by simpa using h) ?_,.cons (by simpa using hp) ?_⟩
      · rwa [tagged_step]
      · rwa [tagged_step]

end P11.Complexity.WorkTape.TwoTrack
