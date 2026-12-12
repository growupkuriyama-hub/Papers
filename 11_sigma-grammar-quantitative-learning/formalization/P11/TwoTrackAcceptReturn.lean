import P11.TwoTrackBoundedLink
import P11.TwoTrackCounter

/-! Turn acceptance into a reusable return without changing the
tape or either head. This is useful for embedding a certified
recognizer's successful check within a larger physical loop. -/
namespace P11.Complexity.WorkTape.TwoTrack.AcceptReturn

open P11.FixedTyping.LabelledGraph

def returnPC {q : ℕ} : Fin (q+1) := rightPC (0 : Fin 1)
def exit {q : ℕ} (p : Fin (q+1)) : Bool :=
  match finSumFinEquiv.symm p with | .inl _ => false | .inr _ => true

def program {q c : ℕ} (M : Source q c) : Source (q+1) c where
  initial := leftPC M.initial
  action p i t a :=
    match finSumFinEquiv.symm p with
    | .inl s =>
      match M.action s i t a with
      | .accept => .next returnPC t .stay .stay
      | op => mapOp leftPC op
    | .inr _ => .next returnPC t .stay .stay

def saved {q n : ℕ} (t : Config q n) : Config (q+1) n :=
  mapConfig (fun _ => returnPC) t

@[simp] theorem inputEntry {q n : ℕ} (p : Config q n) :
    atExit (exit (q:=q)) (mapConfig leftPC p)=false := by
  rcases p with _ | (_ | ⟨p,i,j,t⟩) <;> simp [atExit,exit,mapConfig,leftPC]

theorem last_is_active {q c n : ℕ} (M : Source q c) (input : Fin n → Bool)
    (s : Config q n) (a : Fin c) (hs : s≠none) (he : step M input s a=none) :
    atExit (exit (q:=q)) (saved s)=true := by
  rcases s with _ | (_ | ⟨p,i,j,t⟩)
  · contradiction
  · cases he
  · simp [atExit,exit,saved,mapConfig,returnPC,rightPC]

open Classical in
theorem step_entry {q c n : ℕ} (M : Source q c) (input : Fin n → Bool)
    (s : Config q n) (a : Fin c) :
    step (program M) input (mapConfig leftPC s) a=
      if step M input s a=none ∧ s≠none then saved s else mapConfig leftPC (step M input s a) := by
  classical
  rcases s with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,mapConfig,program,leftPC,Equiv.symm_apply_apply]
  cases he : M.action p (readInput input i) (t j) a with
  | accept => simp [move,moveNat,saved,mapConfig,Counter.put_same]
  | reject => simp [mapOp]
  | next u v di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj,leftPC]

theorem head_saved {q n : ℕ} (s : Config q n) : head (saved s)=head s := head_mapConfig _ _

/-- Any accepting run of the original machine returns at the exact
first accepting instruction, preserving the bank at that point. -/
theorem from_acceptance {q c n k : ℕ} (M : Source q c) (input : Fin n → Bool)
    (s : Config q n) (w : List (Fin c)) (hstart : s≠none)
    (hs : BoundedTrace M input k s w) (ha : read (step M input) s w=none) :
    ∃ z a w', ∃ t : Config q n, w=z++a::w' ∧
      read (step M input) s z=t ∧ t≠none ∧ step M input t a=none ∧
      FirstExit (program M) input (exit (q:=q)) (mapConfig leftPC s) (z++[a]) (saved t) ∧
      BoundedTrace (program M) input k (mapConfig leftPC s) (z++[a]) := by
  induction w generalizing s with
  | nil => exact (hstart ha).elim
  | cons a w ih =>
    cases hs with
    | cons hs hs' =>
      rw [read_cons] at ha
      by_cases he : step M input s a=none
      · have hstep : step (program M) input (mapConfig leftPC s) a=saved s := by
          rw [step_entry,if_pos ⟨he,hstart⟩]
        refine ⟨[],a,w,s,rfl,rfl,hstart,he,.more (inputEntry s) ?_,.cons (by simpa using hs) ?_⟩
        · rw [hstep]; exact .done (last_is_active M input s a hstart he)
        · rw [hstep]; exact .nil (by rwa [head_saved])
      · obtain ⟨z,d,w',t,hw,ht,hn,hacc,hf,hb⟩ := ih _ he hs' ha
        have hstep : step (program M) input (mapConfig leftPC s) a=
            mapConfig leftPC (step M input s a) := by rw [step_entry,if_neg (fun h => he h.1)]
        refine ⟨a::z,d,w',t,by rw [hw]; rfl,by rw [read_cons,ht],hn,hacc,?_,?_⟩
        · exact .more (inputEntry s) (by rwa [hstep])
        · exact .cons (by simpa using hs) (by rwa [hstep])

/-- Converses for arbitrary first-return choices: the original
recognizer really accepts, and the preacceptance tape and both
head positions can be recovered from the returned configuration. -/
theorem to_acceptance {q c n k : ℕ} (M : Source q c) (input : Fin n → Bool)
    (s : Config q n) (u : Config (q+1) n) (w : List (Fin c)) (hstart : s≠none)
    (hf : FirstExit (program M) input (exit (q:=q)) (mapConfig leftPC s) w u)
    (hs : BoundedTrace (program M) input k (mapConfig leftPC s) w) :
    ∃ z a t, w=z++[a] ∧ u=saved t ∧ read (step M input) s z=t ∧ t≠none ∧
      step M input t a=none ∧ BoundedTrace M input k s w := by
  induction w generalizing s u with
  | nil =>
    cases hf with
    | done h => simp at h
  | cons a w ih =>
    cases hf with
    | more _ hf =>
      cases hs with
      | cons hp hs =>
        have hk : head s≤k := by simpa using hp
        by_cases he : step M input s a=none
        · have hx : step (program M) input (mapConfig leftPC s) a=saved s := by
            rw [step_entry,if_pos ⟨he,hstart⟩]
          rw [hx] at hf hs
          cases hf with
          | done _ => exact ⟨[],a,s,rfl,rfl,rfl,hstart,he,.cons hk (by rw [he]; exact .nil (Nat.zero_le _))⟩
          | more hb _ => rw [last_is_active M input s a hstart he] at hb; cases hb
        · have hx : step (program M) input (mapConfig leftPC s) a=
              mapConfig leftPC (step M input s a) := by rw [step_entry,if_neg (fun h => he h.1)]
          rw [hx] at hf hs
          obtain ⟨z,d,t,hz,hu,hr,ht,hnext,hspace⟩ := ih _ _ he hf hs
          exact ⟨a::z,d,t,by rw [hz]; rfl,hu,by rw [read_cons,hr],ht,hnext,.cons hk hspace⟩


private theorem accepted_absorbs {q c n : ℕ} (M : Source q c) (input : Fin n → Bool) (z : List (Fin c)) :
    read (step M input) none z=none := by
  induction z with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Save a specified first accepting boundary, not just some
acceptance witness. The preaccepting state may contain a live
result register needed by the caller. -/
theorem at_accepting_boundary {q c n k : ℕ} (M : Source q c) (input : Fin n → Bool)
    (s t : Config q n) (w : List (Fin c)) (a : Fin c)
    (hr : read (step M input) s w=t) (ht : t≠none) (ha : step M input t a=none)
    (hs : BoundedTrace M input k s w) :
    FirstExit (program M) input (exit (q:=q)) (mapConfig leftPC s) (w++[a]) (saved t) ∧
      BoundedTrace (program M) input k (mapConfig leftPC s) (w++[a]) := by
  induction w generalizing s with
  | nil =>
    change s=t at hr
    subst s
    have hstep : step (program M) input (mapConfig leftPC t) a=saved t := by
      rw [step_entry,if_pos ⟨ha,ht⟩]
    exact ⟨.more (inputEntry t) (by rw [hstep]; exact .done (last_is_active M input t a ht ha)),
      .cons (by simpa using hs.initial_head_le)
        (by rw [hstep]; exact .nil (by simpa only [head_saved] using hs.initial_head_le))⟩
  | cons x w ih =>
    cases hs with
    | cons hs htail =>
      rw [read_cons] at hr
      have hx : step M input s x≠none := by
        intro h
        rw [h,accepted_absorbs] at hr
        exact ht hr.symm
      have hy := step_entry M input s x
      rw [if_neg (fun h => hx h.1)] at hy
      obtain ⟨h,ht'⟩ := ih _ hr htail
      exact ⟨.more (inputEntry s) (by rwa [hy]),.cons (by simpa using hs) (by rwa [hy])⟩

end P11.Complexity.WorkTape.TwoTrack.AcceptReturn
