import P13.PhysicalChoiceLift
import P13.PhysicalCheckedTickFirst
import P13.PhysicalSourceDispatch

/-! The source chooses its actual instruction inside the physical
program. The instruction tag survives the checked bank routine.
Terminal instructions return without modifying the prepared tape. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide
open TwoTrack.Counter (value marker)

def selectedBody {q : ℕ} (inst : Instruction q) : Source PreparedWidth 1 :=
  match inst with
  | .next _ v di dj => checkedTick v di dj
  | _ => checkedTick false .stay .stay

def selectedExit {q : ℕ} (inst : Instruction q) : Fin PreparedWidth→Bool :=
  match inst with
  | .next .. => checkedTickExit
  | _ => fun _ => true

abbrev DispatchTickSize (q : ℕ) :=
  (ActionStartWidth q+ActionWidth q)+(ActionWidth q*PreparedWidth)

def byTag {q : ℕ} (c : ℕ) (tag : Fin (ActionWidth q)) : Source PreparedWidth c :=
  choiceLift c (selectedBody (fromActionTag tag))

def bodyFrame {q : ℕ} (c : ℕ) : Source (ActionWidth q*PreparedWidth) c :=
  frameSource (byTag c) (actionTag (.accept : Instruction q))

def dispatchExit {q : ℕ} : Fin (ActionStartWidth q+ActionWidth q)→Bool :=
  secondExit (fun _ => true)

def executeResume {q : ℕ} (c : ℕ) (tag : Fin (ActionStartWidth q+ActionWidth q)) :
    Fin (ActionWidth q*PreparedWidth) :=
  match finSumFinEquiv.symm tag with
  | .inl _ => (bodyFrame (q:=q) c).initial
  | .inr f => framePC f (byTag c f).initial

def dispatchTick {q c : ℕ} (M : Program q c) : Source (DispatchTickSize q) c :=
  link (actionSelect M) (bodyFrame c) dispatchExit (executeResume c)

def dispatchTickExit {q : ℕ} : Fin (DispatchTickSize q)→Bool :=
  secondExit (frameExit (fun f => selectedExit (fromActionTag f)))

theorem selected_entry_tag {q n : ℕ} (inst : Instruction q) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    checkedEntry i b t=some (some ((selectedBody inst).initial,i,b+1,t)) := by
  cases inst <;> rfl

theorem frame_action_return {q c n : ℕ} (inst : Instruction q) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig (executeResume (q:=q) c) (actionReturn inst i (b+1) t)=
      mapConfig (framePC (actionTag inst)) (checkedEntry i b t) := by
  simp only [resumeConfig,mapConfig,actionReturn,executeResume,rightPC,Equiv.symm_apply_apply]
  rw [selected_entry_tag inst]
  simp [byTag,choiceLift,actionTag_roundtrip,mapConfig]

theorem dispatch_tick_body_first {q c n B : ℕ} (M : Program q c) (x : Fin n→Bool) (a : Fin c)
    (p : Fin q) (obs : InputSymbol) (work : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (hCap : b+1≤B)
    {ws : List (Fin 1)} {z : Config PreparedWidth n}
    (hTrace : BoundedTrace (selectedBody (M.action p obs work a)) x B (checkedEntry i b t) ws)
    (hExit : FirstExit (selectedBody (M.action p obs work a)) x (selectedExit (M.action p obs work a))
      (checkedEntry i b t) ws z) :
    let code := actionTag (M.action p obs work a)
    let as := a::a::ws.map (fun _ => a)
    let start := mapConfig leftPC (actionEntry p obs work i (b+1) t)
    BoundedTrace (dispatchTick M) x B start as ∧
      FirstExit (dispatchTick M) x dispatchTickExit start as (mapConfig rightPC (mapConfig (framePC code) z)) := by
  let inst := M.action p obs work a
  let tag := actionTag inst
  let F := byTag (q:=q) c
  let g := fun f : Fin (ActionWidth q) => selectedExit (fromActionTag f)
  have hStep := actionSelect_step M x a p obs work i (b+1) t
  have hLeftExit : FirstExit (actionSelect M) x dispatchExit (actionEntry p obs work i (b+1) t) [a]
      (actionReturn inst i (b+1) t) := by
    refine .more ?_ ?_
    · simp [atExit,dispatchExit,actionEntry,leftPC,secondExit]
    · rw [hStep]
      apply FirstExit.done
      simp [atExit,dispatchExit,actionReturn,rightPC,secondExit]
  have hLeft : BoundedTrace (actionSelect M) x B (actionEntry p obs work i (b+1) t) [a] := by
    refine .cons hCap ?_
    rw [hStep]
    exact .nil hCap
  have hBody := choiceLift_trace _ x a hTrace
  have hBodyE := choiceLift_first _ x a _ hExit
  have hT : BoundedTrace (F tag) x B (checkedEntry i b t) (ws.map (fun _ => a)) := by
    simpa only [F,byTag,tag,actionTag_roundtrip] using hBody
  have hE : FirstExit (F tag) x (g tag) (checkedEntry i b t) (ws.map (fun _ => a)) z := by
    simpa only [F,g,byTag,tag,actionTag_roundtrip] using hBodyE
  have hRight := frameBounded F (actionTag .accept) tag x hT
  have hRightExit := frameFirstExit F (actionTag .accept) tag x g hE
  have hRet := frame_action_return (c:=c) inst i b t
  obtain ⟨hTotal,_⟩ := hLeftExit.chain_bounded (actionSelect M) (bodyFrame c) dispatchExit
    (executeResume c) x a hLeft (hRet.symm ▸ hRight)
  have hFull := linked_first_exit (actionSelect M) (bodyFrame c) dispatchExit
    (frameExit g) (executeResume c) x a hLeftExit (hRet.symm ▸ hRightExit)
  exact ⟨hTotal,hFull⟩

private theorem actionFirstRead {q c n : ℕ} {M : Source q c} {x : Fin n→Bool}
    {stop : Fin q→Bool} {s u : Config q n} {as : List (Fin c)}
    (h : FirstExit M x stop s as u) : read (TwoTrack.step M x) s as=u := by
  induction h with
  | done => rfl
  | more _ _ ih => exact ih

theorem compiled_dispatch_tick_body {q c n B : ℕ} (M : Program q c) (x : Fin n→Bool) (a : Fin c)
    (p : Fin q) (obs : InputSymbol) (work : Bool) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    (hCap : b+1≤B)
    {ws : List (Fin 1)} {z : Config PreparedWidth n}
    (hTrace : BoundedTrace (selectedBody (M.action p obs work a)) x B (checkedEntry i b t) ws)
    (hExit : FirstExit (selectedBody (M.action p obs work a)) x (selectedExit (M.action p obs work a))
      (checkedEntry i b t) ws z) :
    let code := actionTag (M.action p obs work a)
    let as := expand (a::a::ws.map (fun _ => a))
    let D := compile (dispatchTick M)
    let start := encode (mapConfig leftPC (actionEntry p obs work i (b+1) t))
    as.length=4*(2+ws.length) ∧
      Within D x (2*B+1) start as ∧
      read (unboundedStep D x) start as=encode (mapConfig rightPC (mapConfig (framePC code) z)) := by
  obtain ⟨hT,hE⟩ := dispatch_tick_body_first M x a p obs work i b t hCap hTrace hExit
  refine ⟨?_,hT.expand,?_⟩
  · rw [Counter.expand_length,List.length_cons,List.length_cons,List.length_map]
    omega
  · exact (read_expand _ _ _ _).trans (congrArg encode (actionFirstRead hE))

end P13.Diagnostics.Indexed.PhysicalAdapter
