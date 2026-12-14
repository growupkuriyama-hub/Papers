import P13.PhysicalTableRead.TwoTrackBoundedLink
import P13.PhysicalInputRead.TwoTrackCounterScan

/-! A row-expansion pass for initialization. Each logical work cell is
represented as (data, padding). A payload's padding is a zero bit;
a delimiter or blank is duplicated. The extra cell is written during
the same simulated transition. This is an initializer compiler, not
a simulation that preserves caller modifications of the padding. -/
namespace P11.Complexity.WorkTape.TwoTrack.RowStride

open P11.FixedTyping.LabelledGraph

def padding (b : Symbol) : Symbol := if b.1 then Counter.payload false else b

def spread (t : ℕ → Symbol) (p : ℕ) : Symbol := if p%2=0 then t (p/2) else padding (t (p/2))

@[simp] theorem spread_first (t : ℕ → Symbol) (j : ℕ) : spread t (2*j)=t j := by
  simp [spread,show 2*j%2=0 by omega,show (2*j)/2=j by omega]

@[simp] theorem spread_second (t : ℕ → Symbol) (j : ℕ) :
    spread t (2*j+1)=padding (t j) := by
  simp [spread,show (2*j+1)%2≠0 by omega,show (2*j+1)/2=j by omega]

theorem spread_put (t : ℕ → Symbol) (j : ℕ) (b : Symbol) :
    put (put (spread t) (2*j) b) (2*j+1) (padding b)=spread (put t j b) := by
  funext p
  by_cases h₁ : p=2*j
  · simp [h₁,put]
  by_cases h₂ : p=2*j+1
  · simp [h₂,put]
  have h₃ : p/2≠j := by omega
  simp [put,h₁,h₂,spread,h₃]

private def directionCodec : Fin 3 ≃ Direction where
  toFun x := if x.val=0 then .stay else if x.val=1 then .left else .right
  invFun
    | .stay => 0
    | .left => 1
    | .right => 2
  left_inv := by
    intro x
    have hx := x.isLt
    by_cases h₀ : x.val=0
    · apply Fin.ext; simp [h₀]
    by_cases h₁ : x.val=1
    · apply Fin.ext; simp [h₀,h₁]
    have h₂ : x.val=2 := by omega
    apply Fin.ext; simp [h₀,h₁,h₂]
  right_inv := by intro d; cases d <;> decide

private def sumE {a b : ℕ} {X Y : Type*} (x : Fin a ≃ X) (y : Fin b ≃ Y) :
    Fin (a+b) ≃ X ⊕ Y := finSumFinEquiv.symm.trans (x.sumCongr y)

private def prodE {a b : ℕ} {X Y : Type*} (x : Fin a ≃ X) (y : Fin b ≃ Y) :
    Fin (a*b) ≃ X × Y := finProdFinEquiv.symm.trans (x.prodCongr y)

abbrev Stage (q : ℕ) :=
  Fin q ⊕ ((Fin q × Symbol × Direction) ⊕ ((Fin q × Direction) ⊕ (Fin q × Direction)))

def size (q : ℕ) := q+(q*((2*2)*3)+(q*3+q*3))

def codec (q : ℕ) : Fin (size q) ≃ Stage q :=
  let sym := prodE finTwoEquiv finTwoEquiv
  sumE (.refl _) (sumE (prodE (.refl _) (prodE sym directionCodec))
    (sumE (prodE (.refl _) directionCodec) (prodE (.refl _) directionCodec)))

def entry {q : ℕ} (s : Fin q) : Stage q := .inl s
def shadow {q : ℕ} (s : Fin q) (b : Symbol) (d : Direction) : Stage q := .inr (.inl (s,b,d))
def retreat {q : ℕ} (s : Fin q) (d : Direction) : Stage q := .inr (.inr (.inl (s,d)))
def realign {q : ℕ} (s : Fin q) (d : Direction) : Stage q := .inr (.inr (.inr (s,d)))

private def shadowMove : Direction → Direction
  | .right => .right
  | _ => .left

def retreatMove : Direction → Direction
  | .left => .left
  | _ => .stay

def action {q c : ℕ} (m : Source q c) (s : Stage q) (x : InputSymbol)
    (b : Symbol) (a : Fin c) : Op (size q) :=
  let next := fun s b di dj => Op.next ((codec q).symm s) b di dj
  match s with
  | .inl s =>
    match m.action s x b a with
    | .accept => .accept
    | .reject => .reject
    | .next s' b di dj => next (shadow s' b dj) b di .right
  | .inr (.inl (s,b,d)) => next (retreat s d) (padding b) .stay (shadowMove d)
  | .inr (.inr (.inl (s,d))) => next (realign s d) b .stay (retreatMove d)
  | .inr (.inr (.inr (s,d))) => next (entry s) b .stay (retreatMove d)

def widen {q c : ℕ} (m : Source q c) : Source (size q) c where
  initial := (codec q).symm (entry m.initial)
  action s := action m (codec q s)

def active {q n : ℕ} (s : Stage q) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) :
    Config (size q) n := some (some ((codec q).symm s,i,j,t))

def encode {q n : ℕ} (u : Config q n) : Config (size q) n :=
  match u with
  | none => none
  | some none => some none
  | some (some (s,i,j,t)) => active (entry s) i (2*j) (spread t)

@[simp] theorem encode_initial {q c n : ℕ} (m : Source q c) :
    encode (initial (n:=n) m)=initial (widen m) := by
  have h : spread (fun _ => blank)=(fun _ => blank) := by
    funext j; simp [spread,padding,blank]
  simp [encode,initial,widen,active,h]

private theorem micro_step {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (s : Stage q) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Symbol) (a : Fin c) :
    step (widen m) input (active s i j t) a =
      match action m s (readInput input i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next u b di dj =>
        match move di i with
        | none => some none
        | some i' =>
          match moveNat dj j with
          | none => some none
          | some j' => some (some (u,i',j',put t j b)) := by
  simp only [step,widen,active,Equiv.apply_symm_apply]
  cases action m s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next s b di dj => cases hi : move di i <;> cases hj : moveNat dj j <;> simp [hi,hj]

/-- Only the first choice symbol in a row packet is effective. -/
theorem four_steps {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (u : Config q n) (a b e f : Fin c) :
    read (step (widen m) input) (encode u) [a,b,e,f]=encode (step m input u a) := by
  rcases u with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  change read (step (widen m) input) (active (entry s) i (2*j) (spread t)) [a,b,e,f]=_
  rw [read_cons,micro_step]
  simp only [action,entry,spread_first,step]
  cases h : m.action s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next s' z di dj =>
    cases hi : move di i with
    | none => simp [hi,encode,read_cons,read_nil,step]
    | some i' =>
      simp only [hi,moveNat]
      change read (step (widen m) input)
        (active (shadow s' z dj) i' (2*j+1) (put (spread t) (2*j) z)) [b,e,f] = _
      rw [read_cons,micro_step]
      cases dj with
      | right =>
        simp only [action,shadow,shadowMove,move,moveNat]
        change read (step (widen m) input)
          (active (retreat s' .right) i' (2*j+1+1)
            (put (put (spread t) (2*j) z) (2*j+1) (padding z))) [e,f] = _
        rw [spread_put,read_cons,micro_step]
        simp only [action,retreat,retreatMove,move,moveNat,Counter.put_same]
        change read (step (widen m) input)
          (active (realign s' .right) i' (2*j+1+1) (spread (put t j z))) [f] = _
        rw [read_cons,micro_step]
        simp [action,realign,retreatMove,move,moveNat,Counter.put_same,read_nil,encode,active,-spread_first,
          show 2*j+1+1=2*(j+1) by omega]
      | stay =>
        have hj : 2*j+1≠0 := by omega
        simp only [action,shadow,shadowMove,move,moveNat,if_neg hj,Nat.add_sub_cancel]
        change read (step (widen m) input)
          (active (retreat s' .stay) i' (2*j)
            (put (put (spread t) (2*j) z) (2*j+1) (padding z))) [e,f] = _
        rw [spread_put,read_cons,micro_step]
        simp only [action,retreat,retreatMove,move,moveNat,Counter.put_same]
        change read (step (widen m) input)
          (active (realign s' .stay) i' (2*j) (spread (put t j z))) [f] = _
        rw [read_cons,micro_step]
        simp [action,realign,retreatMove,move,moveNat,Counter.put_same,read_nil,encode,active,-spread_first]
      | left =>
        have hj : 2*j+1≠0 := by omega
        simp only [action,shadow,shadowMove,move,moveNat,if_neg hj,Nat.add_sub_cancel]
        change read (step (widen m) input)
          (active (retreat s' .left) i' (2*j)
            (put (put (spread t) (2*j) z) (2*j+1) (padding z))) [e,f] = _
        rw [spread_put,read_cons,micro_step]
        by_cases hz : j=0
        · subst j
          rfl
        · have hu : 2*j≠0 := by omega
          simp only [action,retreat,retreatMove,move,moveNat,if_neg hu,Counter.put_same]
          change read (step (widen m) input)
            (active (realign s' .left) i' (2*j-1) (spread (put t j z))) [f] = _
          rw [read_cons,micro_step]
          have hv : 2*j-1≠0 := by omega
          simp [action,realign,retreatMove,move,moveNat,Counter.put_same,if_neg hu,if_neg hv,
            if_neg hz,read_nil,encode,active,show 2*j-1-1=2*(j-1) by omega]

theorem read_expand {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (u : Config q n) (as : List (Fin c)) :
    read (step (widen m) input) (encode u) (expand as)=encode (read (step m input) u as) := by
  induction as generalizing u with
  | nil => rfl
  | cons a as ih =>
    change read (step (widen m) input) (encode u) ([a,a,a,a]++expand as)=_
    rw [read_append,four_steps,ih,read_cons]


theorem head_encode {q n : ℕ} (u : Config q n) : head (encode u)=2*head u := by
  rcases u with _ | (_ | ⟨s,i,j,t⟩) <;> rfl

private theorem within_packet {q c n k : ℕ} (m : Source q c) (input : Fin n → Bool)
    (u : Config q n) (a : Fin c) (h₀ : head u≤k) (h₄ : head (step m input u a)≤k) :
    head (read (step (widen m) input) (encode u) [a])≤2*k+1 ∧
    head (read (step (widen m) input) (encode u) [a,a])≤2*k+1 ∧
    head (read (step (widen m) input) (encode u) [a,a,a])≤2*k+1 := by
  rcases u with _ | (_ | ⟨s,i,j,t⟩)
  · simp [encode,head,read_cons,read_nil,step]
  · simp [encode,head,read_cons,read_nil,step]
  change j≤k at h₀
  let p := active (entry s) i (2*j) (spread t)
  change head (read (step (widen m) input) p [a])≤_ ∧
    head (read (step (widen m) input) p [a,a])≤_ ∧
    head (read (step (widen m) input) p [a,a,a])≤_
  simp only [read_cons,read_nil]
  have ht : step (widen m) input p a =
      match m.action s (readInput input i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next s' z di dj =>
        match move di i with
        | none => some none
        | some i' => active (shadow s' z dj) i' (2*j+1) (put (spread t) (2*j) z) := by
    dsimp only [p]
    rw [micro_step]
    simp only [action,entry,spread_first]
    cases m.action s (readInput input i) (t j) a with
    | accept => rfl
    | reject => rfl
    | next s b di dj => cases hi : move di i <;> simp [hi,moveNat,active]
  rw [ht]
  cases hs : m.action s (readInput input i) (t j) a with
  | accept => simp [step,head]
  | reject => simp [step,head]
  | next s' z di dj =>
    cases hi : move di i with
    | none => simp [hi,step,head]
    | some i' =>
      simp only [hi]
      change
        head (active (shadow s' z dj) i' (2*j+1) (put (spread t) (2*j) z))≤2*k+1 ∧ _ ∧ _
      constructor
      · change 2*j+1≤2*k+1; omega
      constructor
      · rw [micro_step]
        cases dj with
        | right =>
          simp [step,hs,hi,moveNat,head] at h₄
          simp [action,shadow,shadowMove,move,moveNat,head]
          omega
        | stay =>
          simp [action,shadow,shadowMove,move,moveNat,head,show 2*j+1≠0 by omega]
          omega
        | left =>
          simp [action,shadow,shadowMove,move,moveNat,head,show 2*j+1≠0 by omega]
          omega
      · rw [micro_step]
        cases dj with
        | right =>
          simp [step,hs,hi,moveNat,head] at h₄
          simp only [action,shadow,shadowMove,move,moveNat]
          change head (step (widen m) input (active (retreat s' .right) i' _ _) a)≤_
          rw [micro_step]
          simp [action,retreat,retreatMove,move,moveNat,head]
          omega
        | stay =>
          simp only [action,shadow,shadowMove,move,moveNat,if_neg (show 2*j+1≠0 by omega),
            Nat.add_sub_cancel]
          change head (step (widen m) input (active (retreat s' .stay) i' _ _) a)≤_
          rw [micro_step]
          simp [action,retreat,retreatMove,move,moveNat,head]
          omega
        | left =>
          simp only [action,shadow,shadowMove,move,moveNat,if_neg (show 2*j+1≠0 by omega),
            Nat.add_sub_cancel]
          change head (step (widen m) input (active (retreat s' .left) i' _ _) a)≤_
          rw [micro_step]
          by_cases hj : 2*j=0
          · simp [action,retreat,retreatMove,move,moveNat,hj,head]
          · simp [action,retreat,retreatMove,move,moveNat,hj,head]
            omega

/-- Includes every unaligned virtual head position created by the
row stride. The ordinary two-track compiler can apply its independent
physical space theorem after this one. -/
theorem bounded_expand {q c n k : ℕ} {m : Source q c} {input : Fin n → Bool}
    {u : Config q n} {as : List (Fin c)} (h : BoundedTrace m input k u as) :
    BoundedTrace (widen m) input (2*k+1) (encode u) (expand as) := by
  induction h with
  | nil hu => exact .nil (by rw [head_encode]; omega)
  | @cons u a as hu hnext ih =>
    obtain ⟨h₁,h₂,h₃⟩ := within_packet m input u a hu hnext.initial_head_le
    have h₄ := four_steps m input u a a a a
    simp only [read_cons,read_nil] at h₁ h₂ h₃ h₄
    change BoundedTrace (widen m) input (2*k+1) (encode u) (a::a::a::a::expand as)
    refine .cons (by rw [head_encode]; omega) (.cons h₁ (.cons h₂ (.cons h₃ ?_)))
    rw [h₄]
    exact ih

end P11.Complexity.WorkTape.TwoTrack.RowStride
