import P11.TwoTrackDecodedObservations

/-! A real input-head read and the decoded work bit select a source
instruction. The instructions are passed as injective finite tags,
not executed as moves on the physical verifier's own heads. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

def selectLeft {c d : ℕ} (fallback : Fin c) (a : Fin (c+d)) : Fin c :=
  match (finSumFinEquiv (m:=c) (n:=d)).symm a with
  | .inl x => x
  | .inr _ => fallback

@[simp] theorem selectLeft_left {c d : ℕ} (fallback a : Fin c) :
    selectLeft fallback (leftPC (r:=d) a)=a := by
  simp [selectLeft,leftPC]

/-- Extend a command by one nonmoving finite dispatch on its first
return. The callback reads the actual input symbol at that instant. -/
def dispatch {q r c d : ℕ} (M : Source q c) (fallback : Fin c)
    (stop : Fin q → Bool)
    (select : Fin q → InputSymbol → Fin d → Option (Fin r)) : Source (q+r) (c+d) where
  initial := leftPC M.initial
  action pc sym b choice :=
    match (finSumFinEquiv (m:=q) (n:=r)).symm pc with
    | .inr z => .next (rightPC z) b .stay .stay
    | .inl x =>
      if stop x then
        match (finSumFinEquiv (m:=c) (n:=d)).symm choice with
        | .inl _ => .reject
        | .inr a =>
          match select x sym a with
          | none => .reject
          | some z => .next (rightPC z) b .stay .stay
      else mapOp leftPC (M.action x sym b (selectLeft fallback choice))

theorem dispatch_running_step {q r c d n : ℕ} (M : Source q c) (fallback : Fin c)
    (stop : Fin q → Bool) (select : Fin q → InputSymbol → Fin d → Option (Fin r))
    (inp : Fin n → Bool) (p : Config q n) (a : Fin c) (h : atExit stop p=false) :
    step (dispatch M fallback stop select) inp (mapConfig leftPC p) (leftPC a)=
      mapConfig leftPC (step M inp p a) := by
  rcases p with _ | (_ | ⟨x,i,j,t⟩)
  · rfl
  · rfl
  change stop x=false at h
  simp only [step,mapConfig,dispatch,leftPC,Equiv.symm_apply_apply,h,if_false]
  have he : selectLeft fallback (finSumFinEquiv (.inl a) : Fin (c+d))=a := selectLeft_left fallback a
  rw [he]
  cases M.action x (readInput inp i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next p b di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj,leftPC]

theorem dispatch_select_step {q r c d n : ℕ} (M : Source q c) (fallback : Fin c)
    (stop : Fin q → Bool) (select : Fin q → InputSymbol → Fin d → Option (Fin r))
    (inp : Fin n → Bool) (x : Fin q) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol)
    (a : Fin d) (h : stop x=true) :
    step (dispatch M fallback stop select) inp (some (some (leftPC x,i,j,t))) (rightPC a)=
      match select x (readInput inp i) a with
      | none => some none
      | some z => some (some (rightPC z,i,j,t)) := by
  simp only [step,dispatch,leftPC,rightPC,Equiv.symm_apply_apply,h,if_true]
  cases hg : select x (readInput inp i) a <;> simp [move,moveNat,Counter.put_same]

def dispatchExit {q r : ℕ} : Fin (q+r) → Bool := rightExit (fun _ => true)

theorem FirstExit.thenDispatch {q r c d n K : ℕ} {M : Source q c}
    {stop : Fin q → Bool} {inp : Fin n → Bool} {p : Config q n} {as : List (Fin c)}
    {x : Fin q} {i : Fin (n+2)} {j : ℕ} {t : ℕ → Symbol}
    (h : FirstExit M inp stop p as (some (some (x,i,j,t))))
    (hb : BoundedTrace M inp K p as) (fallback : Fin c)
    (select : Fin q → InputSymbol → Fin d → Option (Fin r))
    (a : Fin d) (z : Fin r) (hz : select x (readInput inp i) a=some z) :
    FirstExit (dispatch M fallback stop select) inp dispatchExit
      (mapConfig leftPC p) (as.map leftPC++[rightPC a])
      (some (some (rightPC z,i,j,t))) ∧
    BoundedTrace (dispatch M fallback stop select) inp K
      (mapConfig leftPC p) (as.map leftPC++[rightPC a]) := by
  generalize he : (some (some (x,i,j,t)) : Config q n)=u at h
  induction h with
  | done h =>
    cases he
    change stop x=true at h
    have hs := dispatch_select_step M fallback stop select inp x i j t a h
    rw [hz] at hs
    constructor
    · refine .more (rightExit_map_left _ _) ?_
      rw [show mapConfig leftPC (some (some (x,i,j,t)))=some (some (leftPC x,i,j,t)) from rfl,hs]
      exact .done (by simp [atExit,dispatchExit,rightExit,rightPC])
    · refine .cons (by simpa using hb.initial_head_le) ?_
      rw [show mapConfig leftPC (some (some (x,i,j,t)))=some (some (leftPC x,i,j,t)) from rfl,hs]
      exact .nil (by simpa using hb.initial_head_le)
  | @more p a' as u h _ ih =>
    cases hb with
    | cons hp ht =>
      obtain ⟨hx,hs⟩ := ih ht he
      refine ⟨.more (rightExit_map_left _ _) ?_,.cons (by simpa using hp) ?_⟩
      · rwa [dispatch_running_step M fallback stop select inp p a' h]
      · rwa [dispatch_running_step M fallback stop select inp p a' h]

/-- Before the dispatch point all choices replay the same subroutine when
the observed command ignores its choice stream. At the dispatch point
exactly one legal source choice is used. -/
theorem FirstExit.dispatch_inv {q r c d n : ℕ} {M : Source q c}
    {stop : Fin q → Bool} {inp : Fin n → Bool} {p u : Config q n} {as : List (Fin c)}
    (h : FirstExit M inp stop p as u)
    (hBlind : ∀ p x b a d, M.action p x b a=M.action p x b d)
    (fallback : Fin c) (select : Fin q → InputSymbol → Fin d → Option (Fin r))
    {vs : List (Fin (c+d))} {v : Config (q+r) n}
    (hh : FirstExit (dispatch M fallback stop select) inp dispatchExit (mapConfig leftPC p) vs v) :
    ∃ a : Fin d, vs.length=as.length+1 ∧
      v=step (dispatch M fallback stop select) inp (mapConfig leftPC u) (rightPC a) := by
  induction h generalizing vs v with
  | @done u hu =>
    rcases u with _ | (_ | ⟨pc,i,j,t⟩)
    · simp [atExit] at hu
    · simp [atExit] at hu
    change stop pc=true at hu
    cases hh with
    | done he => simp [mapConfig,atExit,dispatchExit,rightExit,leftPC] at he
    | @more _ act rest _ _ hh =>
      let act' := (finSumFinEquiv (m:=c) (n:=d)).symm act
      have he : finSumFinEquiv act'=act := Equiv.apply_symm_apply _ _
      cases ha : act' with
      | inl a =>
        rw [ha] at he
        have hr : step (dispatch M fallback stop select) inp
            (mapConfig leftPC (some (some (pc,i,j,t)))) act=some none := by
          simp only [←he,step,dispatch,mapConfig,leftPC,Equiv.symm_apply_apply,hu,if_true]
        rw [hr] at hh
        have hn {xs : List (Fin (c+d))} :
            ¬FirstExit (dispatch M fallback stop select) inp dispatchExit (some none) xs v := by
          intro h
          induction xs with
          | nil => cases h with | done hs => simp [atExit] at hs
          | cons _ _ ih => cases h with | more _ h' => exact ih h'
        exact (hn hh).elim
      | inr a =>
        rw [ha] at he
        have he' : rightPC a=act := he
        rw [←he'] at hh
        change FirstExit _ _ _ (step (dispatch M fallback stop select) inp
          (some (some (leftPC pc,i,j,t))) (rightPC a)) rest v at hh
        rw [dispatch_select_step M fallback stop select inp pc i j t a hu] at hh
        cases hSel : select pc (readInput inp i) a with
        | none =>
          rw [hSel] at hh
          have hn {xs : List (Fin (c+d))} :
              ¬FirstExit (dispatch M fallback stop select) inp dispatchExit (some none) xs v := by
            intro h
            induction xs with
            | nil => cases h with | done hs => simp [atExit] at hs
            | cons _ _ ih => cases h with | more _ h' => exact ih h'
          exact (hn hh).elim
        | some z =>
          rw [hSel] at hh
          cases hh with
          | done _ =>
            refine ⟨a,rfl,?_⟩
            change _=step (dispatch M fallback stop select) inp
              (some (some (leftPC pc,i,j,t))) (rightPC a)
            rw [dispatch_select_step M fallback stop select inp pc i j t a hu,hSel]
          | more h _ =>
            simp [atExit,dispatchExit,rightExit,rightPC] at h
  | @more p b as u h _ ih =>
    cases hh with
    | done he => rw [dispatchExit,rightExit_map_left _ _] at he; contradiction
    | @more _ act rest _ _ hh =>
      have hs : step (dispatch M fallback stop select) inp (mapConfig leftPC p) act=
          mapConfig leftPC (step M inp p b) := by
        rcases p with _ | (_ | ⟨pc,i,j,t⟩)
        · rfl
        · rfl
        change stop pc=false at h
        simp only [step,mapConfig,dispatch,leftPC,Equiv.symm_apply_apply,h,if_false,
          hBlind pc (readInput inp i) (t j) (selectLeft fallback act) b]
        cases M.action pc (readInput inp i) (t j) b with
        | accept => rfl
        | reject => rfl
        | next p data di dj =>
          cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj,mapOp,leftPC]
      rw [hs] at hh
      obtain ⟨a,hl,hv⟩ := ih hh
      exact ⟨a,by simp only [List.length_cons] at hl ⊢; omega,hv⟩

end P11.Complexity.WorkTape.TwoTrack

namespace P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged

open Outgoing
open P11.FixedTyping.LabelledGraph
open Counter (value)
open Wide (column)

private def splitControl {q r : ℕ} (p : Fin (q+r)) : Option (Fin r) :=
  match (finSumFinEquiv (m:=q) (n:=r)).symm p with
  | .inl _ => none
  | .inr v => some v

@[simp] private theorem splitControl_right {q r : ℕ} (p : Fin r) :
    splitControl (rightPC (q:=q) p)=some p := by
  simp only [splitControl,rightPC,Equiv.symm_apply_apply]

private def splitTag {q r : ℕ} (p : Fin (q*r)) : Fin q × Fin r :=
  (finProdFinEquiv (m:=q) (n:=r)).symm p

@[simp] private theorem splitTag_pair {q r : ℕ} (h : Fin q) (p : Fin r) :
    splitTag (tagPC h p)=(h,p) := Equiv.symm_apply_apply _ _

private theorem splitTag_drive {C K : ℕ} (h : Fin K) (p : Fin (Wide.size C)) :
    splitTag (Wide.drivePC h p)=(h,p) := Equiv.symm_apply_apply _ _

/-- This decoder is used only after the observation exit. Its first
coordinate is invalid precisely when its value equals the sentinel q. -/
def decodedPayload {q : ℕ} (pc : Fin (decodedReadSize q)) :
    Option (Fin q × Bool) :=
  match splitControl (q:=ordinalDecoderSize q) pc with
  | none => none
  | some p =>
    let tag := (splitTag (q:=q+1) (r:=originalReadSize) p).1
    let readPc := (splitTag (q:=q+1) (r:=originalReadSize) p).2
    match splitControl (q:=Wide.lookupSize slots) readPc with
    | none => none
    | some readPc =>
      match splitControl (q:=2) readPc with
      | none => none
      | some readPc =>
        let node := (splitTag (q:=8) (r:=Wide.size slots) readPc).1
        if h : tag.val<q then some (⟨tag.val,h⟩,node==7) else none

@[simp] theorem decodedPayload_done {q : ℕ} (tag : Fin (q+1)) (bit : Bool)
    (p : Fin (Wide.size slots)) :
    decodedPayload (q:=q) (rightPC (tagPC tag
      (rightPC (q:=Wide.lookupSize slots)
        (rightPC (q:=2) (Wide.drivePC (if bit then 7 else 6) p))))) =
      if h : tag.val<q then some (⟨tag.val,h⟩,bit) else none := by
  simp only [decodedPayload,splitControl_right,splitTag_pair,splitTag_drive]
  cases bit <;> rfl

@[simp] theorem decodedOrdinal_payload {q : ℕ} (v : ℕ) (hv : v<q) :
    (decodedOrdinal q v).val=v := by
  simp [decodedOrdinal,Nat.le_of_lt hv]

/-- Finite instruction tags ensure that no instruction field is lost
in the handoff to arithmetic and address-update routines. -/
abbrev instructionTags (q : ℕ) := 2+q*(2*(3*3))

def directionTag : Direction → Fin 3
  | .stay => 0
  | .left => 1
  | .right => 2

def tagDirection (i : Fin 3) : Direction :=
  if i=0 then .stay else if i=1 then .left else .right

@[simp] theorem tagDirection_directionTag (d : Direction) :
    tagDirection (directionTag d)=d := by cases d <;> decide

def instructionTag {q : ℕ} : Instruction q → Fin (instructionTags q)
  | .accept => leftPC 0
  | .reject => leftPC 1
  | .next p b di dj => rightPC (tagPC p (tagPC (finTwoEquiv.symm b) (tagPC (directionTag di) (directionTag dj))))

def tagInstruction {q : ℕ} (p : Fin (instructionTags q)) : Instruction q :=
  match (finSumFinEquiv (m:=2) (n:=q*(2*(3*3)))).symm p with
  | .inl t => if t=0 then .accept else .reject
  | .inr t =>
    let (c,t) := (finProdFinEquiv (m:=q) (n:=2*(3*3))).symm t
    let (b,t) := (finProdFinEquiv (m:=2) (n:=3*3)).symm t
    let (di,dj) := (finProdFinEquiv (m:=3) (n:=3)).symm t
    .next c (finTwoEquiv b) (tagDirection di) (tagDirection dj)

@[simp] theorem tagInstruction_instructionTag {q : ℕ} (op : Instruction q) :
    tagInstruction (instructionTag op)=op := by
  cases op <;> simp [tagInstruction,instructionTag,leftPC,rightPC,tagPC]

theorem instructionTag_injective {q : ℕ} : Function.Injective (instructionTag (q:=q)) :=
  Function.LeftInverse.injective tagInstruction_instructionTag

def selectInstruction {q c : ℕ} (M : Program q c) (p : Fin (decodedReadSize q))
    (sym : InputSymbol) (a : Fin c) : Option (Fin (instructionTags q)) :=
  match decodedPayload p with
  | none => none
  | some (control,b) => some (instructionTag (M.action control sym b a))

def sourceActionCommand {q c : ℕ} (M : Program q c) (hq : 0<q)
    (r : AddressedPatch) (a : InputQuerySlots r) (s : ControlObservationSlots a) :
    Source (decodedReadSize q+instructionTags q) (2+c) :=
  dispatch (decodedReadCommand q hq s.counter r a) 0 decodedReadExit (selectInstruction M)

def observationPC {q : ℕ} (r : AddressedPatch) (tag : Fin (q+1)) (b : Bool) :
    Fin (decodedReadSize q) :=
  let node : Fin 8 := if b then 7 else 6
  rightPC (tagPC tag
    (rightPC (q:=Wide.lookupSize slots)
      (rightPC (q:=2) (Wide.drivePC (C:=slots) node
        ((Wide.codec slots).symm
          (Wide.ready ((packedReadDriver r).cmd node).src ((packedReadDriver r).cmd node).flag))))))

private theorem select_observed {q c : ℕ} (M : Program q c) (r : AddressedPatch)
    (st : Fin q) (b : Bool) (sym : InputSymbol) (choice : Fin c) :
    selectInstruction M (observationPC r (decodedOrdinal q st.val) b) sym choice=
      some (instructionTag (M.action st sym b choice)) := by
  simp only [selectInstruction,observationPC,decodedPayload_done,decodedOrdinal_payload _ st.isLt,
    dif_pos st.isLt]

private theorem decoded_action_blind {q : ℕ} (hq : 0<q) (r : AddressedPatch)
    (a : InputQuerySlots r) (s : ControlObservationSlots a) :
    ∀ p sym b x y, (decodedReadCommand q hq s.counter r a).action p sym b x=
      (decodedReadCommand q hq s.counter r a).action p sym b y := by
  unfold decodedReadCommand
  apply link_action_blind
  · intros; rfl
  · intro pc sym b x y
    simp only [tagged]
    rw [originalRead_action_blind r a.address a.scratch _ _ _ x y]

theorem source_action_replay {q c n N base W : ℕ} (M : Program q c) (r : AddressedPatch)
    (a : InputQuerySlots r) (s : ControlObservationSlots a)
    (inp : Fin n → Bool) (i goal : Fin (n+2)) (B : Bank N base W) (j : ℕ) (hj : j<W)
    (hAddr : value (column a.address B.rows)=goal.val)
    (hIdx : value (column r.patch.index B.rows)=j)
    (hWidth : value (column r.width B.rows)=W-1)
    (st : Fin q) (hState : value (column s.counter B.rows)=st.val) (choice : Fin c) :
    ∃ (w : List (Fin (2+c))) (V : Bank N base W),
      w.length≤4*(slots*W)+i.val+12+
        (q+goal.val+1+2*(W-j)+3)*(4*(slots*W)+3) ∧
      FirstExit (sourceActionCommand M (by omega) r a s) inp dispatchExit
        (mapConfig leftPC (decodedReadStart (by omega) s.counter i base B.tape)) w
        (some (some (rightPC (instructionTag (M.action st (readInput inp goal)
          ((value (column r.patch.target B.rows)).testBit j) choice)),goal,2*(base+1),V.tape))) ∧
      BoundedTrace (sourceActionCommand M (by omega) r a s) inp (2*(base+1+C*W))
        (mapConfig leftPC (decodedReadStart (by omega) s.counter i base B.tape)) w ∧
      ∀ p, p≠s.counter → p≠a.scratch → p≠r.patch.reverseIndex → p≠r.patch.copy →
        column p V.rows=column p B.rows := by
  let hq : 0<q := Nat.zero_lt_of_lt st.isLt
  obtain ⟨ws,V,hl,hf,hb,hk⟩ := decoded_observations_replay hq r a s inp i goal B j hj hAddr hIdx hWidth
  rw [hState] at hf
  let b := (value (column r.patch.target B.rows)).testBit j
  let p := observationPC r (decodedOrdinal q st.val) b
  change FirstExit _ _ _ _ ws (some (some (p,goal,2*(base+1),V.tape))) at hf
  have ha := select_observed M r st b (readInput inp goal) choice
  obtain ⟨he,hs⟩ := hf.thenDispatch hb 0 (selectInstruction M) choice _ ha
  refine ⟨ws.map leftPC++[rightPC choice],V,?_,he,hs,hk⟩
  simp only [List.length_append,List.length_map,List.length_singleton,Nat.add_mul] at hl ⊢
  omega

/-- An arbitrary actual first return encodes an instruction for some
genuine nondeterministic choice; no partial observation or an
out-of-range choice can masquerade as a completed dispatch. -/
theorem source_action_first_return {q c n N base W : ℕ} (M : Program q c) (r : AddressedPatch)
    (a : InputQuerySlots r) (s : ControlObservationSlots a)
    (inp : Fin n → Bool) (i goal : Fin (n+2)) (B : Bank N base W) (j : ℕ) (hj : j<W)
    (hAddr : value (column a.address B.rows)=goal.val)
    (hIdx : value (column r.patch.index B.rows)=j)
    (hWidth : value (column r.width B.rows)=W-1)
    (st : Fin q) (hState : value (column s.counter B.rows)=st.val)
    {xs : List (Fin (2+c))} {u : Config (decodedReadSize q+instructionTags q) n}
    (h : FirstExit (sourceActionCommand M (by omega) r a s) inp dispatchExit
      (mapConfig leftPC (decodedReadStart (by omega) s.counter i base B.tape)) xs u) :
    ∃ (choice : Fin c) (V : Bank N base W),
      xs.length≤4*(slots*W)+i.val+12+
        (q+goal.val+1+2*(W-j)+3)*(4*(slots*W)+3) ∧
      u=some (some (rightPC (instructionTag (M.action st (readInput inp goal)
          ((value (column r.patch.target B.rows)).testBit j) choice)),goal,2*(base+1),V.tape)) ∧
      ∀ p, p≠s.counter → p≠a.scratch → p≠r.patch.reverseIndex → p≠r.patch.copy →
        column p V.rows=column p B.rows := by
  let hq : 0<q := Nat.zero_lt_of_lt st.isLt
  obtain ⟨ws,V,hl,hf,_,hk⟩ := decoded_observations_replay hq r a s inp i goal B j hj hAddr hIdx hWidth
  rw [hState] at hf
  let b := (value (column r.patch.target B.rows)).testBit j
  let p := observationPC r (decodedOrdinal q st.val) b
  change FirstExit _ _ _ _ ws (some (some (p,goal,2*(base+1),V.tape))) at hf
  obtain ⟨choice,hLen,hu⟩ := hf.dispatch_inv (decoded_action_blind hq r a s) 0 (selectInstruction M) h
  have hs := hf.at_end
  change decodedReadExit p=true at hs
  change u=step (dispatch _ _ _ _) inp (some (some (leftPC p,goal,2*(base+1),V.tape))) (rightPC choice) at hu
  rw [dispatch_select_step _ _ _ _ _ _ _ _ _ _ hs,show p=observationPC r (decodedOrdinal q st.val) b from rfl,
    select_observed] at hu
  refine ⟨choice,V,?_,hu,hk⟩
  simp only [Nat.add_mul] at hl ⊢
  omega

end P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged
