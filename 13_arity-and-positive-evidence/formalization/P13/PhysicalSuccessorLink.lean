import P13.PhysicalObservedDispatch
import P13.PhysicalObservedUpdate

/-! Link a physically observed instruction to its corresponding
prepared update. The instruction and old-bit tags survive until
return; a terminal instruction really parks instead of executing a
dummy update if the caller supplies extra clock steps. -/
namespace P13.Diagnostics.Indexed.PhysicalAdapter
open P11.Complexity.WorkTape
open P11.FixedTyping.LabelledGraph
open TwoTrack TwoTrack.Wide

abbrev PostPlanSize (q : ℕ) := 2*ActionWidth q
abbrev SuccessorSize (C q : ℕ) := ObservedDispatchSize C q+PostPlanSize q*ObservedUpdateSize C

def postTag {q : ℕ} (old : Bool) (inst : Instruction q) : Fin (PostPlanSize q) :=
  framePC (tCode old) (actionTag inst)

def postPlan {q : ℕ} (tag : Fin (PostPlanSize q)) : Bool×Instruction q :=
  let (f,a) := (finProdFinEquiv (m:=2) (n:=ActionWidth q)).symm tag
  (finTwoEquiv f,fromActionTag a)

theorem postPlan_roundtrip {q : ℕ} (old : Bool) (inst : Instruction q) :
    postPlan (postTag old inst)=(old,inst) := by
  simp [postPlan,postTag,framePC,tCode,actionTag_roundtrip]

def decodePostTag {C q : ℕ} (pc : Fin (ObservedDispatchSize C q)) : Fin (PostPlanSize q) :=
  match finSumFinEquiv.symm pc with
  | .inl _ => postTag false .reject
  | .inr t =>
    let (f,k) := (finProdFinEquiv (m:=2) (n:=ActionStartWidth q+ActionWidth q)).symm t
    match finSumFinEquiv.symm k with
    | .inl _ => postTag false .reject
    | .inr a => framePC f a

def parkUpdate {C : ℕ} : Source (ObservedUpdateSize C) 1 where
  initial := leftPC (patchEntry false false)
  action p _ v _ := .next p v .stay .stay

def postBody {C q : ℕ} (sel : Fin 6↪Fin C) (plan : Bool×Instruction q) : Source (ObservedUpdateSize C) 1 :=
  match plan.2 with
  | .next _ v di dj =>
    let P := observedUpdate sel v di dj
    ⟨leftPC (patchEntry v plan.1),P.action⟩
  | _ => parkUpdate

def postExit {C q : ℕ} (plan : Bool×Instruction q) : Fin (ObservedUpdateSize C)→Bool :=
  match plan.2 with
  | .next .. => observedUpdateExit
  | _ => fun _ => true

def postStart {C q n : ℕ} (sel : Fin 6↪Fin C) (old : Bool) (inst : Instruction q)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) : Config (ObservedUpdateSize C) n :=
  some (some ((postBody sel (old,inst)).initial,i,b+1,t))

theorem post_live_start {C q n : ℕ} (sel : Fin 6↪Fin C) (old v : Bool)
    (p : Fin q) (di dj : Direction) (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    postStart sel old (.next p v di dj) i b t=observedUpdateStart v old i b t := by rfl

private theorem post_live_same {C q n : ℕ} (sel : Fin 6↪Fin C) (old v : Bool)
    (p : Fin q) (di dj : Direction) (x : Fin n→Bool) (P : Config (ObservedUpdateSize C) n) (a : Fin 1) :
    TwoTrack.step (postBody sel (old,.next p v di dj)) x P a=
      TwoTrack.step (observedUpdate sel v di dj) x P a := by
  rcases P with _|(_|⟨s,i,j,t⟩) <;> rfl

theorem post_live_trace {C q n B : ℕ} (sel : Fin 6↪Fin C) (old v : Bool)
    (p : Fin q) (di dj : Direction) (x : Fin n→Bool) {P : Config (ObservedUpdateSize C) n} {as : List (Fin 1)}
    (h : BoundedTrace (observedUpdate sel v di dj) x B P as) :
    BoundedTrace (postBody sel (old,.next p v di dj)) x B P as := by
  induction h with
  | nil hp => exact .nil hp
  | @cons p' a bs hp _ ih =>
    apply BoundedTrace.cons hp
    rw [post_live_same sel old v p di dj x p' a]
    exact ih

theorem post_live_first {C q n : ℕ} (sel : Fin 6↪Fin C) (old v : Bool)
    (p : Fin q) (di dj : Direction) (x : Fin n→Bool)
    {P U : Config (ObservedUpdateSize C) n} {as : List (Fin 1)}
    (h : FirstExit (observedUpdate sel v di dj) x observedUpdateExit P as U) :
    FirstExit (postBody sel (old,.next p v di dj)) x (postExit (C:=C) (old,.next p v di dj)) P as U := by
  induction h with
  | done hp => exact .done hp
  | @more p' a bs u hp _ ih =>
    apply FirstExit.more hp
    rw [post_live_same sel old v p di dj x p' a]
    exact ih

def postFrame {C q : ℕ} (sel : Fin 6↪Fin C) (c : ℕ) : Source (PostPlanSize q*ObservedUpdateSize C) c :=
  frameSource (fun t => choiceLift c (postBody sel (postPlan t))) (postTag false .reject)

def postResume {C q : ℕ} (sel : Fin 6↪Fin C) (p : Fin (ObservedDispatchSize C q)) :
    Fin (PostPlanSize q*ObservedUpdateSize C) :=
  let tag := decodePostTag p
  framePC tag (postBody sel (postPlan tag)).initial

def physicalSuccessor {C q c : ℕ} (sel : Fin 6↪Fin C) (zero addr scratch : Fin C)
    (M : Program q c) (s : Fin q) : Source (SuccessorSize C q) c :=
  link (observedDispatch zero addr scratch M s) (postFrame sel c) observedDispatchExit (postResume sel)

def physicalSuccessorExit {C q : ℕ} : Fin (SuccessorSize C q)→Bool :=
  secondExit (frameExit (fun p => postExit (postPlan p)))

def physicalSuccessorEnd {C q n : ℕ} (old : Bool) (inst : Instruction q) (z : Config (ObservedUpdateSize C) n) :
    Config (SuccessorSize C q) n := mapConfig rightPC (mapConfig (framePC (postTag old inst)) z)

theorem post_resume_exact {C q n : ℕ} (sel : Fin 6↪Fin C) (old : Bool) (inst : Instruction q)
    (i : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol) :
    resumeConfig (postResume sel) (observedDispatchOutcome inst old i b t)=
      mapConfig (framePC (postTag old inst)) (postStart sel old inst i b t) := by
  simp [resumeConfig,mapConfig,postResume,decodePostTag,observedDispatchOutcome,actionReturn,rightPC,
    framePC,postTag,postStart,postPlan_roundtrip]
  exact congrArg (fun plan => (postBody sel plan).initial) (postPlan_roundtrip old inst)

theorem successor_link_first {C q c n B : ℕ} (sel : Fin 6↪Fin C) (zero addr scratch : Fin C)
    (M : Program q c) (s : Fin q) (x : Fin n→Bool) (a : Fin c) (old : Bool) (inst : Instruction q)
    (I : Fin (n+2)) (b : ℕ) (t : ℕ→Symbol)
    {p : Config (ObservedDispatchSize C q) n} {z : Config (ObservedUpdateSize C) n}
    {as : List (Fin c)} {bs : List (Fin 1)}
    (hA : BoundedTrace (observedDispatch zero addr scratch M s) x B p as)
    (hAE : FirstExit (observedDispatch zero addr scratch M s) x observedDispatchExit p as
      (observedDispatchOutcome inst old I b t))
    (hB : BoundedTrace (postBody sel (old,inst)) x B (postStart sel old inst I b t) bs)
    (hBE : FirstExit (postBody sel (old,inst)) x (postExit (old,inst)) (postStart sel old inst I b t) bs z) :
    let word := as++a::bs.map (fun _ => a)
    BoundedTrace (physicalSuccessor sel zero addr scratch M s) x B (mapConfig leftPC p) word ∧
      FirstExit (physicalSuccessor sel zero addr scratch M s) x physicalSuccessorExit (mapConfig leftPC p) word
        (physicalSuccessorEnd old inst z) := by
  let f := fun tag : Fin (PostPlanSize q) => choiceLift c (postBody sel (postPlan tag))
  let g := fun tag : Fin (PostPlanSize q) => postExit (C:=C) (postPlan tag)
  let tag := postTag old inst
  have hT : BoundedTrace (f tag) x B (postStart sel old inst I b t) (bs.map (fun _ => a)) := by
    simpa only [f,tag,postPlan_roundtrip] using choiceLift_trace _ x a hB
  have hE : FirstExit (f tag) x (g tag) (postStart sel old inst I b t) (bs.map (fun _ => a)) z := by
    simpa only [f,g,tag,postPlan_roundtrip] using choiceLift_first _ x a _ hBE
  have hR := frameBounded f (postTag false .reject) tag x hT
  have hRE := frameFirstExit f (postTag false .reject) tag x g hE
  have hRes := post_resume_exact sel old inst I b t
  obtain ⟨hAll,_⟩ := hAE.chain_bounded (observedDispatch zero addr scratch M s) (postFrame sel c)
    observedDispatchExit (postResume sel) x a hA (hRes.symm ▸ hR)
  have hAllE := linked_first_exit (observedDispatch zero addr scratch M s) (postFrame sel c)
    observedDispatchExit (frameExit g) (postResume sel) x a hAE (hRes.symm ▸ hRE)
  exact ⟨hAll,hAllE⟩

end P13.Diagnostics.Indexed.PhysicalAdapter
