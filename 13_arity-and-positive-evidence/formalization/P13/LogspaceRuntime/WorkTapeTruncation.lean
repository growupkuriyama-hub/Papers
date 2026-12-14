import P13.LogspaceRuntime.BoundedWorkTape

/-! Relate the finite computation graph to an unbounded binary work
tape. Accepting finite runs are exactly the unrestricted accepting
runs whose visited head positions stay inside the specified bound. -/
namespace P11.Complexity.WorkTape

open P11.FixedTyping.LabelledGraph

abbrev UnboundedState (q n : ℕ) :=
  Option (Option (Fin q × Fin (n+2) × ℕ × (ℕ → Bool)))

def unboundedStart {q c n : ℕ} (M : Program q c) : UnboundedState q n :=
  some (some (M.initial,0,0,fun _ => false))

def moveNat (d : Direction) (j : ℕ) : Option ℕ :=
  match d with
  | .stay => some j
  | .left => if j=0 then none else some (j-1)
  | .right => some (j+1)

def writeNat (t : ℕ → Bool) (j : ℕ) (b : Bool) : ℕ → Bool :=
  fun i => if i=j then b else t i

def unboundedStep {q c n : ℕ} (M : Program q c) (input : Fin n → Bool) :
    UnboundedState q n → Fin c → UnboundedState q n
  | none, _ => none
  | some none, _ => some none
  | some (some (control,i,j,tape)), a =>
    match M.action control (readInput input i) (tape j) a with
    | .accept => none
    | .reject => some none
    | .next control' data di dj =>
      match move di i, moveNat dj j with
      | some i', some j' => some (some (control',i',j',writeNat tape j data))
      | _, _ => some none

def inside {q n : ℕ} (k : ℕ) : UnboundedState q n → Prop
  | some (some (_,_,j,_)) => j<k+1
  | _ => True

def truncate {q n : ℕ} (k : ℕ) : UnboundedState q n → State q n k
  | none => accept
  | some none => reject
  | some (some (control,i,j,t)) =>
    if h : j<k+1 then some (some (control,i,⟨j,h⟩,fun p => t p.val))
    else reject

private def cutHead (b : ℕ) (j : ℕ) : Option (Fin b) :=
  if hj : j<b then some ⟨j,hj⟩ else none

private theorem move_cut {b : ℕ} (d : Direction) (p : Fin b) :
    move d p = (moveNat d p.val).bind (cutHead b) := by
  cases d with
  | stay => simp [move,moveNat,cutHead,p.isLt]
  | left =>
    have hb : p.val-1<b := lt_of_le_of_lt (Nat.sub_le _ _) p.isLt
    by_cases he : p.val=0 <;> simp [move,moveNat,cutHead,he,hb]
  | right =>
    by_cases he : p.val+1<b <;> simp [move,moveNat,cutHead,he]

private theorem cut_write {b : ℕ} (t : ℕ → Bool) (p : Fin b) (a : Bool) :
    (fun i : Fin b => writeNat t p.val a i.val) = write (fun i => t i.val) p a := by
  funext i
  have he : i.val=p.val ↔ i=p := Fin.ext_iff.symm
  simp only [writeNat,write,he]

theorem truncate_step {q c n : ℕ} (M : Program q c) (input : Fin n → Bool)
    (k : ℕ) (p : UnboundedState q n) (a : Fin c) (hp : inside k p) :
    truncate k (unboundedStep M input p a) = step M input (truncate k p) a := by
  rcases p with _ | (_ | ⟨control,i,j,t⟩)
  · rfl
  · rfl
  · have hj : j<k+1 := hp
    let p : Fin (k+1) := ⟨j,hj⟩
    have ht : truncate k (some (some (control,i,j,t))) = some (some (control,i,p,fun l => t l.val)) := by
      simp only [truncate,dif_pos hj,p]
    rw [ht]
    simp only [unboundedStep,step]
    change (truncate k (match M.action control (readInput input i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next st b di dj =>
        match move di i,moveNat dj j with
        | some i',some j' => some (some (st,i',j',writeNat t j b))
        | _,_ => some none)) = _
    cases M.action control (readInput input i) (t j) a with
    | accept => rfl
    | reject => rfl
    | next st b di dj =>
      change truncate k (match move di i,moveNat dj j with
        | some i',some j' => some (some (st,i',j',writeNat t j b))
        | _,_ => some none) = (match move di i,move dj p with
        | some i',some j' => some (some (st,i',j',write (fun l => t l.val) p b))
        | _,_ => reject)
      have hm : move dj p = (moveNat dj j).bind (cutHead (k+1)) := move_cut dj p
      rw [hm]
      cases hi : move di i <;> cases hd : moveNat dj j
      · simp only [hi,hd,Option.bind_none]; rfl
      · simp only [hi,hd,Option.some_bind]; rfl
      · simp only [hi,hd,Option.bind_none]; rfl
      · rename_i i' j'
        by_cases h : j'<k+1
        · simp only [hi,hd,Option.some_bind,cutHead,dif_pos h,truncate]
          have he := cut_write t (⟨j,hj⟩ : Fin (k+1)) b
          rw [he]
        · simp only [hi,hd,Option.some_bind,cutHead,dif_neg h,truncate]

private theorem truncate_outside {q n k : ℕ} {p : UnboundedState q n}
    (h : ¬ inside k p) : truncate k p = reject := by
  rcases p with _ | (_ | ⟨st,i,j,t⟩)
  · exact (h trivial).elim
  · exact (h trivial).elim
  · change ¬ j<k+1 at h
    simp [truncate,h]

private theorem truncate_accept_iff {q n : ℕ} (k : ℕ) (p : UnboundedState q n) :
    truncate k p = accept ↔ p=none := by
  rcases p with _ | (_ | ⟨st,i,j,t⟩)
  · simp [truncate,accept]
  · simp [truncate,accept,reject]
  · by_cases h : j<k+1 <;> simp [truncate,accept,reject,h]

private theorem read_reject {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    (w : List (Fin c)) : read (step (k:=k) M input) reject w = reject := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- The head bound must hold for every prefix configuration, including
the initial and final configurations. An out-of-bound branch is not
silently treated as an accepting branch of the unrestricted machine. -/
inductive Within {q c n : ℕ} (M : Program q c) (input : Fin n → Bool) (k : ℕ) :
    UnboundedState q n → List (Fin c) → Prop
  | nil {p} : inside k p → Within M input k p []
  | cons {p a w} : inside k p → Within M input k (unboundedStep M input p a) w →
      Within M input k p (a::w)

theorem within_replay {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    {p : UnboundedState q n} {w : List (Fin c)} (h : Within M input k p w) :
    read (step M input) (truncate k p) w = truncate k (read (unboundedStep M input) p w) := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    rw [read_cons,read_cons,← truncate_step M input k _ _ hp]
    exact ih

theorem finite_accepting_replay {q c n k : ℕ} (M : Program q c) (input : Fin n → Bool)
    {p : UnboundedState q n} (hp : inside k p) {w : List (Fin c)}
    (h : read (step M input) (truncate k p) w = accept) :
    Within M input k p w ∧ read (unboundedStep M input) p w = none := by
  induction w generalizing p with
  | nil => exact ⟨.nil hp,(truncate_accept_iff k p).mp h⟩
  | cons a w ih =>
    rw [read_cons,← truncate_step M input k _ _ hp] at h
    have hnext : inside k (unboundedStep M input p a) := by
      by_contra hn
      rw [truncate_outside hn,read_reject] at h
      contradiction
    obtain ⟨hs,hr⟩ := ih hnext h
    exact ⟨.cons hp hs,hr⟩

theorem accepts_iff_unbounded_within {q c n : ℕ} (M : Program q c) (input : Fin n → Bool) (k : ℕ) :
    Accepts M input k ↔
      ∃ w, Within M input k (unboundedStart M) w ∧
        read (unboundedStep M input) (unboundedStart M) w = none := by
  have hstart : inside k (unboundedStart (n:=n) M) := Nat.zero_lt_succ _
  have ht : truncate k (unboundedStart (n:=n) M) = start M := by
    simp [truncate,unboundedStart,start]
  constructor
  · rintro ⟨w,hw⟩
    rw [← ht] at hw
    exact ⟨w,finite_accepting_replay M input hstart hw⟩
  · rintro ⟨w,hs,hw⟩
    refine ⟨w,?_⟩
    rw [← ht,within_replay M input hs,hw]
    rfl

/-- The configured finite simulation is exact for any program with
the indicated upper bound on its accepting computations, even if
some nonaccepting branches temporarily leave the bound. -/
theorem accepts_iff_unbounded_of_bound {q c n : ℕ} (M : Program q c) (input : Fin n → Bool) (k : ℕ)
    (bound : ∀ w, read (unboundedStep M input) (unboundedStart M) w = none →
      Within M input k (unboundedStart M) w) :
    Accepts M input k ↔ Reach (unboundedStep M input) (unboundedStart M) none := by
  rw [accepts_iff_unbounded_within]
  exact ⟨fun ⟨w,_,hw⟩ => ⟨w,hw⟩,fun ⟨w,hw⟩ => ⟨w,bound w hw,hw⟩⟩

def workHead {q n : ℕ} : UnboundedState q n → ℕ
  | some (some (_,_,j,_)) => j
  | _ => 0

theorem inside_iff_head {q n : ℕ} (k : ℕ) (p : UnboundedState q n) :
    inside k p ↔ workHead p ≤ k := by
  rcases p with _ | (_ | ⟨st,i,j,t⟩) <;> simp [inside,workHead,Nat.lt_succ_iff]

private theorem moveNat_le {d : Direction} {i j : ℕ} (h : moveNat d i=some j) :
    j ≤ i+1 := by
  cases d with
  | stay => have he : i=j := Option.some.inj h; omega
  | left =>
    by_cases hz : i=0
    · simp [moveNat,hz] at h
    · have he : i-1=j := by simpa only [moveNat,hz,if_false,Option.some.injEq] using h
      omega
  | right => exact (Option.some.inj h).symm.le

theorem workHead_step_le {q c n : ℕ} (M : Program q c) (input : Fin n → Bool)
    (p : UnboundedState q n) (a : Fin c) :
    workHead (unboundedStep M input p a) ≤ workHead p+1 := by
  rcases p with _ | (_ | ⟨st,i,j,t⟩)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [unboundedStep,workHead]
    cases M.action st (readInput input i) (t j) a with
    | accept => exact Nat.zero_le _
    | reject => exact Nat.zero_le _
    | next st b di dj =>
      cases hi : move di i <;> cases hj : moveNat dj j <;> simp only [hi,hj,workHead]
      all_goals first | exact Nat.zero_le _ | exact moveNat_le hj

theorem within_of_length {q c n : ℕ} (M : Program q c) (input : Fin n → Bool)
    (k : ℕ) (p : UnboundedState q n) (w : List (Fin c))
    (h : workHead p+w.length ≤ k) : Within M input k p w := by
  induction w generalizing p with
  | nil => exact .nil ((inside_iff_head k p).mpr (by simpa using h))
  | cons a w ih =>
    have hc := workHead_step_le M input p a
    simp only [List.length_cons] at h
    exact .cons ((inside_iff_head k p).mpr (by omega)) (ih _ (by omega))

theorem Within.mono {q c n k l : ℕ} {M : Program q c} {input : Fin n → Bool}
    {p : UnboundedState q n} {w : List (Fin c)} (h : Within M input k p w) (hle : k≤l) :
    Within M input l p w := by
  induction h with
  | nil hp => exact .nil ((inside_iff_head _ _).mpr (((inside_iff_head _ _).mp hp).trans hle))
  | cons hp _ ih =>
    exact .cons ((inside_iff_head _ _).mpr (((inside_iff_head _ _).mp hp).trans hle)) ih

/-- The unbounded language is exactly the union of its bounded-tape
approximants. A finite accepting path of length m visits only cell
indices at most m. -/
theorem unbounded_iff_exists_limit {q c n : ℕ} (M : Program q c) (input : Fin n → Bool) :
    Reach (unboundedStep M input) (unboundedStart M) none ↔ ∃ k, Accepts M input k := by
  constructor
  · rintro ⟨w,hw⟩
    have h : workHead (unboundedStart M : UnboundedState q n)+w.length ≤ w.length := by
      simp [workHead,unboundedStart]
    exact ⟨w.length,(accepts_iff_unbounded_within M input _).mpr
      ⟨w,within_of_length M input _ _ _ h,hw⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨w,_,hw⟩ := (accepts_iff_unbounded_within M input k).mp h
    exact ⟨w,hw⟩

end P11.Complexity.WorkTape
