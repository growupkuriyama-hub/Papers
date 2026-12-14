import P13.LogspaceRuntime.WorkTapeTruncation

/-! A fixed four-symbol work tape, with symbols represented by bit pairs.
The source has the same read-only input and movement conventions as the
binary model. This file compiles one source step to four physical steps. -/
namespace P11.Complexity.WorkTape.TwoTrack

open P11.FixedTyping.LabelledGraph

abbrev Symbol := Bool × Bool
def blank : Symbol := (false,false)

inductive Op (q : ℕ) where
  | accept
  | reject
  | next (control : Fin q) (data : Symbol) (inputMove workMove : Direction)

structure Source (q c : ℕ) where
  initial : Fin q
  action : Fin q → InputSymbol → Symbol → Fin c → Op q

abbrev Config (q n : ℕ) :=
  Option (Option (Fin q × Fin (n+2) × ℕ × (ℕ → Symbol)))

def initial {q c n : ℕ} (m : Source q c) : Config q n :=
  some (some (m.initial,0,0,fun _ => blank))

def put (t : ℕ → Symbol) (j : ℕ) (b : Symbol) : ℕ → Symbol :=
  fun p => if p=j then b else t p

def step {q c n : ℕ} (m : Source q c) (input : Fin n → Bool) :
    Config q n → Fin c → Config q n
  | none, _ => none
  | some none, _ => some none
  | some (some (s,i,j,t)), a =>
    match m.action s (readInput input i) (t j) a with
    | .accept => none
    | .reject => some none
    | .next s' b di dj =>
      match move di i,moveNat dj j with
      | some i',some j' => some (some (s',i',j',put t j b))
      | _,_ => some none

def pack (t : ℕ → Symbol) (p : ℕ) : Bool :=
  if p%2=0 then (t (p/2)).1 else (t (p/2)).2

@[simp] theorem pack_first (t : ℕ → Symbol) (j : ℕ) : pack t (2*j)=(t j).1 := by
  have he : 2*j%2=0 := by omega
  have hd : (2*j)/2=j := by omega
  simp [pack,he,hd]

@[simp] theorem pack_second (t : ℕ → Symbol) (j : ℕ) : pack t (2*j+1)=(t j).2 := by
  have he : (2*j+1)%2≠0 := by omega
  have hd : (2*j+1)/2=j := by omega
  simp [pack,he,hd]

theorem pack_put (t : ℕ → Symbol) (j : ℕ) (x y : Bool) :
    writeNat (writeNat (pack t) (2*j+1) y) (2*j) x = pack (put t j (x,y)) := by
  funext p
  by_cases h0 : p=2*j
  · simp [h0,writeNat,put]
  · by_cases h1 : p=2*j+1
    · simp [h1,writeNat,h0,put]
    · have hd : p/2≠j := by omega
      simp [writeNat,h0,h1,pack,put,hd]

private def dirCodec : Fin 3 ≃ Direction where
  toFun i := if i.val=0 then .stay else if i.val=1 then .left else .right
  invFun
    | .stay => 0
    | .left => 1
    | .right => 2
  left_inv := by
    intro i
    by_cases h0 : i.val=0
    · apply Fin.ext; simp [h0]
    · by_cases h1 : i.val=1
      · apply Fin.ext; simp [h0,h1]
      · have hi : i.val=2 := by have := i.isLt; omega
        apply Fin.ext; simp [h0,h1,hi]
  right_inv := by intro d; cases d <;> decide

/-- Aligned, reading the second bit, writing the first bit, or taking
the second half of a virtual head movement. No index depends on input size. -/
abbrev Phase (q : ℕ) :=
  Fin q ⊕ ((Fin q × Bool) ⊕ ((Fin q × Bool × Direction) ⊕ (Fin q × Direction)))

def aligned {q : ℕ} (s : Fin q) : Phase q := .inl s
def reading {q : ℕ} (s : Fin q) (b : Bool) : Phase q := .inr (.inl (s,b))
def writing {q : ℕ} (s : Fin q) (b : Bool) (d : Direction) : Phase q := .inr (.inr (.inl (s,b,d)))
def shifting {q : ℕ} (s : Fin q) (d : Direction) : Phase q := .inr (.inr (.inr (s,d)))

def controlSize (q : ℕ) := q+(q*2+(q*(2*3)+q*3))

private def sumE {a b : ℕ} {X Y : Type*} (x : Fin a ≃ X) (y : Fin b ≃ Y) :
    Fin (a+b) ≃ X ⊕ Y := finSumFinEquiv.symm.trans (x.sumCongr y)

private def prodE {a b : ℕ} {X Y : Type*} (x : Fin a ≃ X) (y : Fin b ≃ Y) :
    Fin (a*b) ≃ X × Y := finProdFinEquiv.symm.trans (x.prodCongr y)

def phaseCodec (q : ℕ) : Fin (controlSize q) ≃ Phase q :=
  sumE (.refl _) (sumE (prodE (.refl _) finTwoEquiv)
    (sumE (prodE (.refl _) (prodE finTwoEquiv dirCodec)) (prodE (.refl _) dirCodec)))

def codeAction {q c : ℕ} (m : Source q c) (p : Phase q) (i : InputSymbol)
    (b : Bool) (a : Fin c) : Instruction (controlSize q) :=
  let next := fun t x di dj => Instruction.next ((phaseCodec q).symm t) x di dj
  match p with
  | .inl s => next (reading s b) b .stay .right
  | .inr (.inl (s,x)) =>
    match m.action s i (x,b) a with
    | .accept => .accept
    | .reject => .reject
    | .next t data di dj => next (writing t data.1 dj) data.2 di .left
  | .inr (.inr (.inl (t,x,d))) => next (shifting t d) x .stay d
  | .inr (.inr (.inr (t,d))) => next (aligned t) b .stay d

def compile {q c : ℕ} (m : Source q c) : Program (controlSize q) c where
  initial := (phaseCodec q).symm (aligned m.initial)
  action p := codeAction m (phaseCodec q p)

def active {q n : ℕ} (s : Phase q) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Bool) :
    UnboundedState (controlSize q) n :=
  some (some ((phaseCodec q).symm s,i,j,t))

def encode {q n : ℕ} : Config q n → UnboundedState (controlSize q) n
  | none => none
  | some none => some none
  | some (some (s,i,j,t)) => active (aligned s) i (2*j) (pack t)

@[simp] theorem encode_initial {q c n : ℕ} (m : Source q c) :
    encode (initial (n:=n) m) = unboundedStart (compile m) := by
  have hp : pack (fun _ => blank) = (fun _ => false) := by
    funext p
    simp [pack,blank]
  simp [encode,initial,unboundedStart,compile,active,hp]

@[simp] theorem encode_accept {q n : ℕ} (p : Config q n) : encode p=none ↔ p=none := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩) <;> simp [encode,active]

@[simp] theorem write_same_value (t : ℕ → Bool) (j : ℕ) : writeNat t j (t j)=t := by
  funext p
  by_cases he : p=j <;> simp [writeNat,he]

theorem micro_step {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (s : Phase q) (i : Fin (n+2)) (j : ℕ) (t : ℕ → Bool) (a : Fin c) :
    unboundedStep (compile m) input (active s i j t) a =
      match codeAction m s (readInput input i) (t j) a with
      | .accept => none
      | .reject => some none
      | .next p b di dj =>
        match move di i,moveNat dj j with
        | some i',some j' => some (some (p,i',j',writeNat t j b))
        | _,_ => some none := by
  simp only [active,unboundedStep,compile,Equiv.apply_symm_apply]
  cases codeAction m s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next p b di dj => cases move di i <;> cases moveNat dj j <;> rfl

theorem move_twice {j : ℕ} (d : Direction) :
    (moveNat d (2*j)).bind (moveNat d) = (moveNat d j).map (fun j' => 2*j') := by
  cases d with
  | stay => rfl
  | right =>
    change some (2*j+1+1)=some (2*(j+1))
    rfl
  | left =>
    by_cases hj : j=0
    · subst j; simp [moveNat]
    · have h0 : 2*j≠0 := by omega
      have h1 : 2*j-1≠0 := by omega
      have hfirst : moveNat .left (2*j) = some (2*j-1) := by simp [moveNat,h0]
      have hsecond : moveNat .left (2*j-1) = some (2*j-1-1) := by simp [moveNat,h1]
      have hvirt : moveNat .left j = some (j-1) := by simp [moveNat,hj]
      rw [hfirst,Option.some_bind,hsecond,hvirt]
      change some (2*j-1-1) = some (2*(j-1))
      simp only [Option.some.injEq]
      omega

/-- Only the second physical choice is read by the source program. The
first/third/fourth choices cannot alter its outcome. -/
theorem four_steps {q c n : ℕ} (m : Source q c) (input : Fin n → Bool)
    (p : Config q n) (a₀ a a₂ a₃ : Fin c) :
    read (unboundedStep (compile m) input) (encode p) [a₀,a,a₂,a₃] =
      encode (step m input p a) := by
  rcases p with _ | (_ | ⟨s,i,j,t⟩)
  · rfl
  · rfl
  change read (unboundedStep (compile m) input) (active (aligned s) i (2*j) (pack t))
    [a₀,a,a₂,a₃] = _
  rw [read_cons,micro_step]
  simp only [codeAction,aligned,move,moveNat,pack_first]
  have hkeep : writeNat (pack t) (2*j) (t j).1 = pack t := by rw [←pack_first,write_same_value]
  rw [hkeep]
  change read (unboundedStep (compile m) input)
    (active (reading s (t j).1) i (2*j+1) (pack t)) [a,a₂,a₃] =
    encode (step m input (some (some (s,i,j,t))) a)
  rw [read_cons,micro_step]
  simp only [codeAction,reading,pack_second,step]
  have ht : ((t j).1,(t j).2) = t j := Prod.eta _
  rw [ht]
  cases h : m.action s (readInput input i) (t j) a with
  | accept => rfl
  | reject => rfl
  | next s' b di dj =>
    have hl : 2*j+1 ≠ 0 := by omega
    have hl' : moveNat .left (2*j+1) = some (2*j) := by simp [moveNat,hl]
    simp only [hl']
    cases hi : move di i with
    | none => rfl
    | some i' =>
      change read (unboundedStep (compile m) input)
        (active (writing s' b.1 dj) i' (2*j) (writeNat (pack t) (2*j+1) b.2)) [a₂,a₃] = _
      rw [read_cons,micro_step]
      simp only [codeAction,writing,move]
      cases hp : moveNat dj (2*j) with
      | none =>
        have h' := move_twice (j:=j) dj
        rw [hp] at h'
        cases hj : moveNat dj j with
        | none => rfl
        | some j' => simp [hj] at h'
      | some u =>
        change read (unboundedStep (compile m) input)
          (active (shifting s' dj) i' u
            (writeNat (writeNat (pack t) (2*j+1) b.2) (2*j) b.1)) [a₃] = _
        rw [read_cons,micro_step]
        simp only [codeAction,shifting,move,write_same_value,read_nil]
        have h' := move_twice (j:=j) dj
        rw [hp] at h'
        simp only [Option.some_bind] at h'
        rw [h']
        cases hj : moveNat dj j with
        | none => rfl
        | some j' =>
          obtain ⟨x,y⟩ := b
          simp [encode,active,pack_put]

end P11.Complexity.WorkTape.TwoTrack
