import P13.PhysicalReadBoth
import P13.PhysicalDispatchTick

/-! Read both source observations from the physical tapes and then
select the original instruction with the original choice symbol.
The old work bit survives selection as a finite-control flag. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker symbolPC)

abbrev ObservedActionSize (q : ℕ) := 2*(ActionStartWidth q+ActionWidth q)
abbrev ObservedDispatchSize (C q : ℕ) := ReadBothSize C+ObservedActionSize q

def observationCode {C : ℕ} (p : Fin (ReadBothSize C)) : Fin 4×Bool :=
  match finSumFinEquiv.symm p with
  | .inl _ => (0,false)
  | .inr v =>
    let (f,k) := (finProdFinEquiv (m:=4) (n:=BitWidth)).symm v
    (f,bankBitFlag k)

def observedAction {q c : ℕ} (M : Program q c) : Source (ObservedActionSize q) c :=
  frameSource (fun _ => actionSelect M) (0 : Fin 2)

def observedDispatchResume {C q : ℕ} (s : Fin q) (p : Fin (ReadBothSize C)) :
    Fin (ObservedActionSize q) :=
  let (obs,old) := observationCode p
  framePC (tCode old) (leftPC (requestTag s (tagSymbol obs) old))

def observedDispatch {C q c : ℕ} (zero addr scratch : Fin C) (M : Program q c) (s : Fin q) :
    Source (ObservedDispatchSize C q) c :=
  link (choiceLift c (readBoth zero addr scratch)) (observedAction M) readBothExit
    (observedDispatchResume s)

def observedDispatchExit {C q : ℕ} : Fin (ObservedDispatchSize C q)→Bool :=
  secondExit (frameExit (fun _ => dispatchExit))

def observedDispatchOutcome {C q n : ℕ} (inst : Instruction q) (old : Bool)
    (I : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config (ObservedDispatchSize C q) n :=
  mapConfig rightPC (mapConfig (framePC (tCode old)) (actionReturn inst I (b+1) t))

theorem observed_dispatch_resume {C q n : ℕ} (s : Fin q) (obs : InputSymbol) (old : Bool)
    (I : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig (observedDispatchResume (C:=C) s) (readBothOutcome obs old I b t)=
      mapConfig (framePC (tCode old)) (actionEntry s obs old I (b+1) t) := by
  simp [resumeConfig,mapConfig,readBothOutcome,observedDispatchResume,observationCode,rightPC,
    framePC,bankBitSourceEnd,bankBitFlag,probeBackward,probeFlag_back,tagSymbol_roundtrip,actionEntry,Nat.add_assoc]
  rfl

private theorem action_one_first {q c n B : ℕ} (M : Program q c) (x : Fin n→Bool) (a : Fin c)
    (s : Fin q) (obs : InputSymbol) (old : Bool) (I : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (hCap : b+1≤B) :
    let p := actionEntry s obs old I (b+1) t
    let u := actionReturn (M.action s obs old a) I (b+1) t
    FirstExit (actionSelect M) x dispatchExit p [a] u ∧ BoundedTrace (actionSelect M) x B p [a] := by
  have h := actionSelect_step M x a s obs old I (b+1) t
  refine ⟨.more ?_ ?_,.cons hCap ?_⟩
  · simp [dispatchExit,actionEntry,atExit,secondExit,leftPC]
  · rw [h]
    exact .done (by simp [dispatchExit,actionReturn,atExit,secondExit,rightPC])
  · rw [h]
    exact .nil hCap

theorem observed_dispatch_first {C q c n B : ℕ} (zero addr scratch : Fin C)
    (M : Program q c) (x : Fin n→Bool) (a : Fin c) (s : Fin q)
    (obs : InputSymbol) (old : Bool) (I : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    {p : Config (ReadBothSize C) n} {bs : List (Fin 1)}
    (hCap : b+1≤B)
    (hB : BoundedTrace (readBoth zero addr scratch) x B p bs)
    (hE : FirstExit (readBoth zero addr scratch) x readBothExit p bs (readBothOutcome obs old I b t)) :
    let as := bs.map (fun _ => a)++[a,a]
    let u := observedDispatchOutcome (C:=C) (M.action s obs old a) old I b t
    BoundedTrace (observedDispatch zero addr scratch M s) x B (mapConfig leftPC p) as ∧
      FirstExit (observedDispatch zero addr scratch M s) x observedDispatchExit (mapConfig leftPC p) as u := by
  let left := choiceLift c (readBoth zero addr scratch)
  let f := fun _ : Fin 2 => actionSelect M
  let g := fun _ : Fin 2 => @dispatchExit q
  have hLeft := choiceLift_trace _ x a hB
  have hLeftE := choiceLift_first _ x a _ hE
  obtain ⟨hRightE,hRight⟩ := action_one_first M x a s obs old I b t hCap
  have hR := frameBounded f (0 : Fin 2) (tCode old) x hRight
  have hRE := frameFirstExit f (0 : Fin 2) (tCode old) x g hRightE
  have hRes := observed_dispatch_resume (C:=C) s obs old I b t
  obtain ⟨hTotal,_⟩ := hLeftE.chain_bounded left (observedAction M) readBothExit
    (observedDispatchResume s) x a hLeft (hRes.symm ▸ hR)
  have hAll := linked_first_exit left (observedAction M) readBothExit (frameExit g)
    (observedDispatchResume s) x a hLeftE (hRes.symm ▸ hRE)
  exact ⟨hTotal,hAll⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
