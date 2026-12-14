import P13.PhysicalCounting.TwoTrackCommandLoop

/-! Put heterogeneous finite control sizes into a common product
dispatcher. Padding changes neither an instruction count nor a head
position. States outside the embedded original control reject, and
an aligned original start can never enter that padding. -/
namespace P11.Complexity.WorkTape.TwoTrack.CommandLoop

open P11.FixedTyping.LabelledGraph

def pad {q Q c : ℕ} (h : q≤Q) (M : Source q c) : Source Q c where
  initial := M.initial.castLE h
  action s x t a :=
    if hs : s.val<q then mapOp (Fin.castLE h) (M.action ⟨s.val,hs⟩ x t a) else .reject

def padExit {q Q : ℕ} (e : Fin q → Bool) (p : Fin Q) : Bool :=
  if h : p.val<q then e ⟨p.val,h⟩ else false

@[simp] theorem pad_atExit {q Q n : ℕ} (h : q≤Q) (e : Fin q → Bool) (s : Config q n) :
    atExit (padExit e) (mapConfig (Fin.castLE h) s)=atExit e s := by
  rcases s with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp [atExit,mapConfig,padExit,p.isLt]

theorem pad_step {q Q c n : ℕ} (h : q≤Q) (M : Source q c) (input : Fin n → Bool)
    (s : Config q n) (a : Fin c) :
    step (pad h M) input (mapConfig (Fin.castLE h) s) a =
      mapConfig (Fin.castLE h) (step M input s a) := by
  rcases s with _ | (_ | ⟨p,i,j,t⟩)
  · rfl
  · rfl
  simp only [step,pad,mapConfig,Fin.coe_castLE,dif_pos p.isLt,Fin.eta]
  cases M.action p (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next v w di dj =>
    cases hi : move di i <;> cases hj : moveNat dj j <;> simp [mapOp,hi,hj]

theorem pad_replay {q Q c n : ℕ} (h : q≤Q) (M : Source q c) (input : Fin n → Bool)
    (s : Config q n) (w : List (Fin c)) :
    read (step (pad h M) input) (mapConfig (Fin.castLE h) s) w =
      mapConfig (Fin.castLE h) (read (step M input) s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => rw [read_cons,read_cons,pad_step,ih]

theorem pad_bounded_iff {q Q c n k : ℕ} (h : q≤Q) (M : Source q c) (input : Fin n → Bool)
    (s : Config q n) (w : List (Fin c)) :
    BoundedTrace (pad h M) input k (mapConfig (Fin.castLE h) s) w ↔ BoundedTrace M input k s w := by
  induction w generalizing s with
  | nil =>
    constructor <;> intro hs <;> exact .nil (by simpa using hs.initial_head_le)
  | cons a w ih =>
    constructor
    · intro hs
      cases hs with
      | cons hp ht => rw [pad_step] at ht; exact .cons (by simpa using hp) ((ih _).mp ht)
    · intro hs
      cases hs with
      | cons hp ht =>
        exact .cons (by simpa using hp) (by rw [pad_step]; exact (ih _).mpr ht)

theorem pad_first {q Q c n : ℕ} (h : q≤Q) (M : Source q c) (input : Fin n → Bool)
    (e : Fin q → Bool) {s t : Config q n} {w : List (Fin c)} (ht : FirstExit M input e s w t) :
    FirstExit (pad h M) input (padExit e) (mapConfig (Fin.castLE h) s) w
      (mapConfig (Fin.castLE h) t) := by
  induction ht with
  | done he => exact .done (by simpa only [pad_atExit] using he)
  | more he _ ih =>
    exact .more (by simpa only [pad_atExit] using he) (by rw [pad_step]; exact ih)

theorem pad_first_inverse {q Q c n : ℕ} (h : q≤Q) (M : Source q c) (input : Fin n → Bool)
    (e : Fin q → Bool) (s : Config q n) (t : Config Q n) (w : List (Fin c))
    (ht : FirstExit (pad h M) input (padExit e) (mapConfig (Fin.castLE h) s) w t) :
    ∃ u, t=mapConfig (Fin.castLE h) u ∧ FirstExit M input e s w u := by
  induction w generalizing s t with
  | nil =>
    cases ht with
    | done he => exact ⟨s,rfl,.done (by simpa only [pad_atExit] using he)⟩
  | cons a w ih =>
    cases ht with
    | more he ht =>
      rw [pad_step] at ht
      obtain ⟨u,hr,hu⟩ := ih _ _ ht
      exact ⟨u,hr,.more (by simpa only [pad_atExit] using he) hu⟩

end P11.Complexity.WorkTape.TwoTrack.CommandLoop
